#[cfg(feature = "webrtc")]
use crate::webrtc::{self, is_webrtc_endpoint};
use crate::{
    config::{Config, NetworkType},
    tcp::FramedStream,
    udp::FramedSocket,
    websocket::{self, check_ws, is_ws_endpoint},
    ResultType, Stream,
};
use anyhow::Context;
use std::{
    collections::HashMap,
    io,
    net::{IpAddr, Ipv4Addr, SocketAddr},
    sync::{Arc, Mutex as StdMutex, OnceLock},
    time::{Duration, Instant},
};
use tokio::net::{TcpSocket, ToSocketAddrs, UdpSocket};
use tokio_socks::{IntoTargetAddr, TargetAddr};

/// Installed by the desktop client only. Listeners and explicit proxies keep their own routing.
pub struct DirectSocketPolicy {
    pub active: fn() -> bool,
    pub tcp: fn(&TcpSocket, SocketAddr),
    pub udp: fn(&UdpSocket),
    pub allow_ice_ip: fn(IpAddr) -> bool,
}

static DIRECT_POLICY: OnceLock<DirectSocketPolicy> = OnceLock::new();

pub fn set_direct_socket_policy(policy: DirectSocketPolicy) {
    if DIRECT_POLICY.set(policy).is_ok() {
        #[cfg(feature = "webrtc")]
        let _ = ::webrtc::util::vnet::net::UDP_SOCKET_HOOK.set(configure_udp);
    }
}

pub(crate) fn direct_policy() -> Option<&'static DirectSocketPolicy> {
    DIRECT_POLICY.get().filter(|p| (p.active)())
}

pub fn configure_udp(socket: &UdpSocket) {
    if let Some(policy) = direct_policy() {
        (policy.udp)(socket);
    }
}

fn configure_registration(socket: &FramedSocket) {
    if let FramedSocket::Direct(socket) = socket {
        configure_udp(socket.get_ref());
    }
}

pub fn is_fake_proxy_ip(ip: IpAddr) -> bool {
    match ip.to_canonical() {
        IpAddr::V4(v) => matches!(v.octets(), [198, 18..=19, _, _]),
        IpAddr::V6(v) => {
            v.segments()[..3] == [0xfdfe, 0xdcba, 0x9876]
                || v.segments()[..3] == [0x2001, 0x0002, 0x0000]
        }
    }
}

fn target_is_fake_proxy_ip(target: &TargetAddr<'_>) -> bool {
    matches!(target, TargetAddr::Ip(addr) if is_fake_proxy_ip(addr.ip()))
}

static DIRECT_DNS_CACHE: OnceLock<StdMutex<HashMap<String, (Vec<IpAddr>, Instant)>>> =
    OnceLock::new();

pub fn clear_direct_dns_cache() {
    if let Some(cache) = DIRECT_DNS_CACHE.get() {
        cache.lock().unwrap().clear();
    }
}

fn parse_target_host_port(target: &str) -> Option<(&str, u16)> {
    if let Some(rest) = target.strip_prefix('[') {
        let (host, port_part) = rest.split_once("]:")?;
        Some((host, port_part.parse::<u16>().ok()?))
    } else {
        let (host, port_part) = target.rsplit_once(':')?;
        if host.is_empty() || host.contains(':') {
            return None;
        }
        Some((host, port_part.parse::<u16>().ok()?))
    }
}

fn encode_dns_query(host: &str, txid: u16, qtype: u16) -> Option<Vec<u8>> {
    let host = host.trim_end_matches('.');
    if host.is_empty() || host.len() > 253 {
        return None;
    }
    let mut pkt = Vec::with_capacity(host.len() + 20);
    pkt.extend_from_slice(&txid.to_be_bytes());
    pkt.extend_from_slice(&0x0100u16.to_be_bytes());
    pkt.extend_from_slice(&1u16.to_be_bytes());
    pkt.extend_from_slice(&[0u8; 6]);
    for label in host.split('.') {
        if label.is_empty() || label.len() > 63 || !label.is_ascii() {
            return None;
        }
        pkt.push(label.len() as u8);
        pkt.extend_from_slice(label.as_bytes());
    }
    pkt.push(0);
    pkt.extend_from_slice(&qtype.to_be_bytes());
    pkt.extend_from_slice(&1u16.to_be_bytes());
    Some(pkt)
}

fn skip_dns_name(pkt: &[u8], mut off: usize) -> Option<usize> {
    for _ in 0..128 {
        let len = *pkt.get(off)? as usize;
        if len == 0 {
            return Some(off + 1);
        }
        if len & 0xc0 == 0xc0 {
            pkt.get(off + 1)?;
            return Some(off + 2);
        }
        if len & 0xc0 != 0 {
            return None;
        }
        off = off.checked_add(1 + len)?;
        if off > pkt.len() {
            return None;
        }
    }
    None
}

fn parse_dns_response(pkt: &[u8], expected_txid: u16, expected_qtype: u16) -> Option<Vec<IpAddr>> {
    if pkt.len() < 12 {
        return None;
    }
    let txid = u16::from_be_bytes([pkt[0], pkt[1]]);
    let flags = u16::from_be_bytes([pkt[2], pkt[3]]);
    if txid != expected_txid || (flags & 0x8000) == 0 {
        return None;
    }
    if (flags & 0x000f) != 0 {
        return Some(Vec::new());
    }
    let qdcount = u16::from_be_bytes([pkt[4], pkt[5]]) as usize;
    let ancount = u16::from_be_bytes([pkt[6], pkt[7]]) as usize;
    let mut off = 12;
    for _ in 0..qdcount {
        off = skip_dns_name(pkt, off)?.checked_add(4)?;
        if off > pkt.len() {
            return None;
        }
    }
    let mut ips = Vec::new();
    for _ in 0..ancount {
        off = skip_dns_name(pkt, off)?;
        let hdr = pkt.get(off..off + 10)?;
        let rtype = u16::from_be_bytes([hdr[0], hdr[1]]);
        let rclass = u16::from_be_bytes([hdr[2], hdr[3]]);
        let rdlen = u16::from_be_bytes([hdr[8], hdr[9]]) as usize;
        off += 10;
        let rdata = pkt.get(off..off + rdlen)?;
        off += rdlen;
        if rclass == 1 && rtype == expected_qtype {
            if rtype == 1 && rdlen == 4 {
                ips.push(IpAddr::from([rdata[0], rdata[1], rdata[2], rdata[3]]));
            } else if rtype == 28 && rdlen == 16 {
                let mut b = [0u8; 16];
                b.copy_from_slice(rdata);
                ips.push(IpAddr::from(b));
            }
        }
    }
    Some(ips)
}

fn direct_dns_servers(policy: &DirectSocketPolicy) -> Vec<SocketAddr> {
    let mut servers = Vec::with_capacity(4);
    #[cfg(unix)]
    for path in ["/run/systemd/resolve/resolv.conf", "/etc/resolv.conf"] {
        if let Ok(text) = std::fs::read_to_string(path) {
            for line in text.lines() {
                let line = line.split('#').next().unwrap_or("").trim();
                let Some(rest) = line.strip_prefix("nameserver") else {
                    continue;
                };
                if let Ok(IpAddr::V4(v4)) = rest.trim().parse::<IpAddr>() {
                    let ip = IpAddr::V4(v4);
                    if !v4.is_loopback()
                        && !v4.is_unspecified()
                        && !v4.is_link_local()
                        && !is_fake_proxy_ip(ip)
                        && (policy.allow_ice_ip)(ip)
                    {
                        let addr = SocketAddr::new(ip, 53);
                        if !servers.contains(&addr) {
                            servers.push(addr);
                        }
                    }
                }
            }
        }
    }
    for fallback in [
        Ipv4Addr::new(223, 5, 5, 5),
        Ipv4Addr::new(119, 29, 29, 29),
        Ipv4Addr::new(1, 1, 1, 1),
        Ipv4Addr::new(8, 8, 8, 8),
    ] {
        if servers.len() >= 4 {
            break;
        }
        let addr = SocketAddr::new(IpAddr::V4(fallback), 53);
        if !servers.contains(&addr) {
            servers.push(addr);
        }
    }
    servers.truncate(4);
    servers
}

async fn query_direct_dns(host: &str, policy: &DirectSocketPolicy) -> Option<Vec<IpAddr>> {
    const TTL: Duration = Duration::from_secs(60);
    const MAX_ENTRIES: usize = 64;
    let key = host.to_ascii_lowercase();
    let cache = DIRECT_DNS_CACHE.get_or_init(Default::default);
    {
        let mut guard = cache.lock().unwrap();
        if let Some((ips, ts)) = guard.get(&key) {
            if ts.elapsed() < TTL {
                return Some(ips.clone());
            }
        }
        guard.retain(|_, (_, ts)| ts.elapsed() < TTL);
    }

    let seed = crate::time_based_rand() as u16;
    let txid_a = seed | 1;
    let txid_aaaa = txid_a.wrapping_add(2);
    let query_a = encode_dns_query(&key, txid_a, 1)?;
    let query_aaaa = encode_dns_query(&key, txid_aaaa, 28)?;
    let servers = direct_dns_servers(policy);
    if servers.is_empty() {
        return None;
    }

    let socket = UdpSocket::bind("0.0.0.0:0").await.ok()?;
    (policy.udp)(&socket);
    for server in servers.iter().take(3) {
        let _ = socket.send_to(&query_a, server).await;
        let _ = socket.send_to(&query_aaaa, server).await;
    }

    let mut v4_ips = Vec::new();
    let mut v6_ips = Vec::new();
    let mut got_a = false;
    let mut got_aaaa = false;
    let mut buf = [0u8; 512];
    let _ = super::timeout(800, async {
        while !(got_a && got_aaaa) {
            let recv_fut = socket.recv_from(&mut buf);
            let pkt = if got_a {
                match super::timeout(40, recv_fut).await {
                    Ok(Ok((n, _))) => &buf[..n],
                    _ => break,
                }
            } else {
                match recv_fut.await {
                    Ok((n, _)) => &buf[..n],
                    Err(_) => break,
                }
            };
            if !got_a {
                if let Some(ips) = parse_dns_response(pkt, txid_a, 1) {
                    for ip in ips {
                        if !is_fake_proxy_ip(ip) && (policy.allow_ice_ip)(ip) && !v4_ips.contains(&ip)
                        {
                            v4_ips.push(ip);
                        }
                    }
                    if !v4_ips.is_empty() {
                        got_a = true;
                    }
                    continue;
                }
            }
            if !got_aaaa {
                if let Some(ips) = parse_dns_response(pkt, txid_aaaa, 28) {
                    for ip in ips {
                        if !is_fake_proxy_ip(ip) && (policy.allow_ice_ip)(ip) && !v6_ips.contains(&ip)
                        {
                            v6_ips.push(ip);
                        }
                    }
                    got_aaaa = true;
                }
            }
        }
    })
    .await;

    v4_ips.extend(v6_ips);
    if v4_ips.is_empty() {
        return None;
    }
    {
        let mut guard = cache.lock().unwrap();
        if guard.len() >= MAX_ENTRIES {
            guard.clear();
        }
        guard.insert(key, (v4_ips.clone(), Instant::now()));
    }
    Some(v4_ips)
}

/// Resolves `target` (`host:port`), bypassing Clash/Mihomo Fake-IP DNS when `DirectSocketPolicy`
/// is active and the OS resolver returns only placeholder addresses.
pub async fn lookup_host_direct(target: &str) -> io::Result<Vec<SocketAddr>> {
    if let Ok(addr) = target.parse::<SocketAddr>() {
        return Ok(vec![addr]);
    }
    let Some(policy) = direct_policy() else {
        return Ok(tokio::net::lookup_host(target).await?.collect());
    };
    let Some((host, port)) = parse_target_host_port(target) else {
        return Ok(tokio::net::lookup_host(target).await?.collect());
    };
    if let Ok(ip) = host.parse::<IpAddr>() {
        return Ok(vec![SocketAddr::new(ip, port)]);
    }
    let os_res = tokio::net::lookup_host(target).await;
    if let Ok(iter) = os_res {
        let os_addrs: Vec<SocketAddr> = iter.collect();
        let real_addrs: Vec<SocketAddr> = os_addrs
            .iter()
            .copied()
            .filter(|a| !is_fake_proxy_ip(a.ip()) && (policy.allow_ice_ip)(a.ip()))
            .collect();
        if !real_addrs.is_empty() {
            return Ok(real_addrs);
        }
        if let Some(ips) = query_direct_dns(host, policy).await {
            return Ok(ips.into_iter().map(|ip| SocketAddr::new(ip, port)).collect());
        }
        if !os_addrs.is_empty() {
            return Ok(os_addrs);
        }
        return Err(io::Error::new(
            io::ErrorKind::NotFound,
            format!("no resolved addresses for {target}"),
        ));
    }
    if let Some(ips) = query_direct_dns(host, policy).await {
        return Ok(ips.into_iter().map(|ip| SocketAddr::new(ip, port)).collect());
    }
    os_res.map(|it| it.collect())
}

#[inline]
pub fn check_port<T: std::string::ToString>(host: T, port: i32) -> String {
    let host = host.to_string();
    if crate::is_ipv6_str(&host) {
        if host.starts_with('[') {
            return host;
        }
        return format!("[{host}]:{port}");
    }
    if !host.contains(':') {
        return format!("{host}:{port}");
    }
    host
}

#[inline]
pub fn increase_port<T: std::string::ToString>(host: T, offset: i32) -> String {
    let host = host.to_string();
    if crate::is_ipv6_str(&host) {
        if host.starts_with('[') {
            let tmp: Vec<&str> = host.split("]:").collect();
            if tmp.len() == 2 {
                let port: i32 = tmp[1].parse().unwrap_or(0);
                if port > 0 {
                    return format!("{}]:{}", tmp[0], port + offset);
                }
            }
        }
    } else if host.contains(':') {
        let tmp: Vec<&str> = host.split(':').collect();
        if tmp.len() == 2 {
            let port: i32 = tmp[1].parse().unwrap_or(0);
            if port > 0 {
                return format!("{}:{}", tmp[0], port + offset);
            }
        }
    }
    host
}

pub fn split_host_port<T: std::string::ToString>(host: T) -> Option<(String, i32)> {
    let host = host.to_string();
    if crate::is_ipv6_str(&host) {
        if host.starts_with('[') {
            let tmp: Vec<&str> = host.split("]:").collect();
            if tmp.len() == 2 {
                let port: i32 = tmp[1].parse().unwrap_or(0);
                if port > 0 {
                    return Some((format!("{}]", tmp[0]), port));
                }
            }
        }
    } else if host.contains(':') {
        let tmp: Vec<&str> = host.split(':').collect();
        if tmp.len() == 2 {
            let port: i32 = tmp[1].parse().unwrap_or(0);
            if port > 0 {
                return Some((tmp[0].to_string(), port));
            }
        }
    }
    None
}

pub fn test_if_valid_server(host: &str, test_with_proxy: bool) -> String {
    let host = check_port(host, 0);
    use std::net::ToSocketAddrs;

    if test_with_proxy && NetworkType::ProxySocks == Config::get_network_type() {
        test_if_valid_server_for_proxy_(&host)
    } else {
        match host.to_socket_addrs() {
            Err(err) => err.to_string(),
            Ok(_) => "".to_owned(),
        }
    }
}

#[inline]
pub fn test_if_valid_server_for_proxy_(host: &str) -> String {
    // `&host.into_target_addr()` is defined in `tokio-socs`, but is a common pattern for testing,
    // it can be used for both `socks` and `http` proxy.
    match &host.into_target_addr() {
        Err(err) => err.to_string(),
        Ok(_) => "".to_owned(),
    }
}

pub trait IsResolvedSocketAddr {
    fn resolve(&self) -> Option<&SocketAddr>;
}

impl IsResolvedSocketAddr for SocketAddr {
    fn resolve(&self) -> Option<&SocketAddr> {
        Some(self)
    }
}

impl IsResolvedSocketAddr for String {
    fn resolve(&self) -> Option<&SocketAddr> {
        None
    }
}

impl IsResolvedSocketAddr for &str {
    fn resolve(&self) -> Option<&SocketAddr> {
        None
    }
}

// This function checks if the target is a websocket endpoint and connects accordingly.
#[inline]
pub async fn connect_tcp<
    't,
    T: IntoTargetAddr<'t> + ToSocketAddrs + IsResolvedSocketAddr + std::fmt::Display,
>(
    target: T,
    ms_timeout: u64,
) -> ResultType<crate::Stream> {
    #[cfg(feature = "webrtc")]
    if is_webrtc_endpoint(&target.to_string()) {
        return Ok(Stream::WebRTC(
            webrtc::WebRTCStream::new(&target.to_string(), false, ms_timeout).await?,
        ));
    }
    let target_str = check_ws(&target.to_string());
    if is_ws_endpoint(&target_str) {
        return Ok(Stream::WebSocket(
            websocket::WsFramedStream::new(target_str, None, ms_timeout).await?,
        ));
    }
    connect_tcp_local(target, None, ms_timeout).await
}

// This function connects directly to the target without checking for websocket endpoints.
pub async fn connect_tcp_local<
    't,
    T: IntoTargetAddr<'t> + ToSocketAddrs + IsResolvedSocketAddr + std::fmt::Display,
>(
    target: T,
    local: Option<SocketAddr>,
    ms_timeout: u64,
) -> ResultType<Stream> {
    if let Some(conf) = Config::get_socks() {
        return Ok(Stream::Tcp(
            FramedStream::connect(target, local, &conf, ms_timeout).await?,
        ));
    }

    if let Some(target_addr) = target.resolve() {
        if let Some(local_addr) = local {
            if local_addr.is_ipv6() && target_addr.is_ipv4() {
                let resolved_target = query_nip_io(target_addr).await?;
                return Ok(Stream::Tcp(
                    FramedStream::new(resolved_target, Some(local_addr), ms_timeout).await?,
                ));
            }
        }
    }

    Ok(Stream::Tcp(
        FramedStream::new(target, local, ms_timeout).await?,
    ))
}

#[inline]
pub fn is_ipv4(target: &TargetAddr<'_>) -> bool {
    match target {
        TargetAddr::Ip(addr) => addr.is_ipv4(),
        _ => true,
    }
}

#[inline]
pub async fn query_nip_io(addr: &SocketAddr) -> ResultType<SocketAddr> {
    lookup_host_direct(&format!("{}.nip.io:{}", addr.ip(), addr.port()))
        .await?
        .into_iter()
        .find(|x| x.is_ipv6())
        .context("Failed to get ipv6 from nip.io")
}

#[inline]
pub fn ipv4_to_ipv6(addr: String, ipv4: bool) -> String {
    if !ipv4 && crate::is_ipv4_str(&addr) {
        if let Some(ip) = addr.split(':').next() {
            return addr.replace(ip, &format!("{ip}.nip.io"));
        }
    }
    addr
}

/// The resolver's preferred address for `target`: first in getaddrinfo's RFC 6724 order, so NAT64's
/// synthesized IPv6 leads on a v6-only host. Preferred, not proven reachable: what `test_target`
/// falls back to, and what the controller's NAT test takes as is to spare itself the proof.
async fn resolve_target(target: &str) -> ResultType<SocketAddr> {
    lookup_host_direct(target)
        .await?
        .into_iter()
        .next()
        .context(format!("Failed to look up host for {target}"))
}

/// The address of `target` a TCP connection reaches, the resolver's candidates tried in order until
/// one answers: an AAAA the server refuses is passed over for its A record, which the order alone
/// would not do. For the rendezvous registration and the punch reply, which live on what it picks.
async fn test_target(target: &str) -> ResultType<SocketAddr> {
    if let Ok(Ok(s)) = super::timeout(1000, crate::tcp::connect_direct(target)).await {
        if let Ok(addr) = s.peer_addr() {
            return Ok(addr);
        }
    }
    resolve_target(target).await
}

#[inline]
pub async fn new_direct_udp_for(target: &str) -> ResultType<(Arc<UdpSocket>, SocketAddr)> {
    let peer_addr = test_target(target).await?;
    let local_addr = Config::get_any_listen_addr(peer_addr.is_ipv4());
    let socket = UdpSocket::bind(local_addr).await?;
    if !is_fake_proxy_ip(peer_addr.ip()) {
        configure_udp(&socket);
    }
    Ok((Arc::new(socket), peer_addr))
}

/// `new_direct_udp_for` on the resolver's preferred address, with no handshake to prove it and a
/// second at most for the lookup: for the controller's NAT test, once per connection, where the
/// proof cost a round trip right before the connection it then opens to the same host.
#[inline]
pub async fn new_direct_udp_for_unverified(
    target: &str,
) -> ResultType<(Arc<UdpSocket>, SocketAddr)> {
    let peer_addr = super::timeout(1000, resolve_target(target)).await??;
    let local_addr = Config::get_any_listen_addr(peer_addr.is_ipv4());
    let socket = UdpSocket::bind(local_addr).await?;
    if !is_fake_proxy_ip(peer_addr.ip()) {
        configure_udp(&socket);
    }
    Ok((Arc::new(socket), peer_addr))
}

#[inline]
pub async fn new_udp_for(
    target: &str,
    ms_timeout: u64,
) -> ResultType<(FramedSocket, TargetAddr<'static>)> {
    let (ipv4, target) = if NetworkType::Direct == Config::get_network_type() {
        let addr = test_target(target).await?;
        (addr.is_ipv4(), addr.into_target_addr()?)
    } else {
        (true, target.into_target_addr()?)
    };
    let socket = new_udp(Config::get_any_listen_addr(ipv4), ms_timeout).await?;
    if !target_is_fake_proxy_ip(&target) {
        configure_registration(&socket);
    }
    Ok((socket, target.to_owned()))
}

async fn new_udp<T: ToSocketAddrs>(local: T, ms_timeout: u64) -> ResultType<FramedSocket> {
    match Config::get_socks() {
        None => Ok(FramedSocket::new(local).await?),
        Some(conf) => {
            let socket = FramedSocket::new_proxy(
                conf.proxy.as_str(),
                local,
                conf.username.as_str(),
                conf.password.as_str(),
                ms_timeout,
            )
            .await?;
            Ok(socket)
        }
    }
}

pub async fn rebind_udp_for(
    target: &str,
) -> ResultType<Option<(FramedSocket, TargetAddr<'static>)>> {
    if Config::get_network_type() != NetworkType::Direct {
        return Ok(None);
    }
    let addr = test_target(target).await?;
    let v4 = addr.is_ipv4();
    let socket = FramedSocket::new(Config::get_any_listen_addr(v4)).await?;
    if !is_fake_proxy_ip(addr.ip()) {
        configure_registration(&socket);
    }
    Ok(Some((socket, addr.into_target_addr()?.to_owned())))
}

#[cfg(test)]
mod tests {
    use std::net::ToSocketAddrs;

    use super::*;

    #[test]
    fn test_nat64() {
        test_nat64_async();
    }

    #[tokio::main(flavor = "current_thread")]
    async fn test_nat64_async() {
        assert_eq!(ipv4_to_ipv6("1.1.1.1".to_owned(), true), "1.1.1.1");
        assert_eq!(ipv4_to_ipv6("1.1.1.1".to_owned(), false), "1.1.1.1.nip.io");
        assert_eq!(
            ipv4_to_ipv6("1.1.1.1:8080".to_owned(), false),
            "1.1.1.1.nip.io:8080"
        );
        assert_eq!(
            ipv4_to_ipv6("rustdesk.com".to_owned(), false),
            "rustdesk.com"
        );
        if ("rustdesk.com:80")
            .to_socket_addrs()
            .unwrap()
            .next()
            .unwrap()
            .is_ipv6()
        {
            assert!(query_nip_io(&"1.1.1.1:80".parse().unwrap())
                .await
                .unwrap()
                .is_ipv6());
            return;
        }
        assert!(query_nip_io(&"1.1.1.1:80".parse().unwrap()).await.is_err());
    }

    #[test]
    fn test_test_if_valid_server() {
        assert!(!test_if_valid_server("a", false).is_empty());
        // on Linux, "1" is resolved to "0.0.0.1"
        assert!(test_if_valid_server("1.1.1.1", false).is_empty());
        assert!(test_if_valid_server("1.1.1.1:1", false).is_empty());
        assert!(test_if_valid_server("microsoft.com", false).is_empty());
        assert!(test_if_valid_server("microsoft.com:1", false).is_empty());

        // with proxy
        // `:0` indicates `let host = check_port(host, 0);` is called.
        assert!(test_if_valid_server_for_proxy_("a:0").is_empty());
        assert!(test_if_valid_server_for_proxy_("1.1.1.1:0").is_empty());
        assert!(test_if_valid_server_for_proxy_("1.1.1.1:1").is_empty());
        assert!(test_if_valid_server_for_proxy_("abc.com:0").is_empty());
        assert!(test_if_valid_server_for_proxy_("abcd.com:1").is_empty());
    }

    #[test]
    fn test_check_port() {
        assert_eq!(check_port("[1:2]:12", 32), "[1:2]:12");
        assert_eq!(check_port("1:2", 32), "[1:2]:32");
        assert_eq!(check_port("z1:2", 32), "z1:2");
        assert_eq!(check_port("1.1.1.1", 32), "1.1.1.1:32");
        assert_eq!(check_port("1.1.1.1:32", 32), "1.1.1.1:32");
        assert_eq!(check_port("test.com:32", 0), "test.com:32");
        assert_eq!(increase_port("[1:2]:12", 1), "[1:2]:13");
        assert_eq!(increase_port("1.2.2.4:12", 1), "1.2.2.4:13");
        assert_eq!(increase_port("1.2.2.4", 1), "1.2.2.4");
        assert_eq!(increase_port("test.com", 1), "test.com");
        assert_eq!(increase_port("test.com:13", 4), "test.com:17");
        assert_eq!(increase_port("1:13", 4), "1:13");
        assert_eq!(increase_port("22:1:13", 4), "22:1:13");
        assert_eq!(increase_port("z1:2", 1), "z1:3");
    }
}
