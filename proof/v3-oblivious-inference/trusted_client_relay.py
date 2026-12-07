"""Configure the upstream TCP connection on a separately launched V3 observer."""
from contextlib import contextmanager
from functools import partial
import ipaddress
import socket


def check_target(host, port):
    if type(host) is not str or not host.strip() or host != host.strip() or "\0" in host:
        raise ValueError("supply a relay hostname or IP address")
    if type(port) is not int or not 1 <= port <= 65535:
        raise ValueError("upstream relay port must be in 1..65535")


def check_endpoint(endpoint):
    if type(endpoint) is not list or len(endpoint) not in (2,4) or type(endpoint[0]) is not str:
        raise ValueError("invalid TCP endpoint")
    ip = ipaddress.ip_address(endpoint[0])
    check_target(endpoint[0], endpoint[1])
    if ip.version == 4 and len(endpoint) == 2:
        return 4
    if (ip.version == 6 and len(endpoint) == 4
            and type(endpoint[2]) is int and 0 <= endpoint[2] < (1 << 20)
            and type(endpoint[3]) is int and 0 <= endpoint[3] < (1 << 32)):
        return 6
    raise ValueError("invalid TCP endpoint family or IPv6 scope")


def check_upstream_observer(record):
    if (type(record) is not dict or set(record) != {"configured_host","configured_port","tcp_local","tcp_peer",
            "sample_clock_domain","monotonic_clock","placement_evidence"}
            or record["sample_clock_domain"] != "observer-host" or record["monotonic_clock"] != "CLOCK_MONOTONIC"
            or record["placement_evidence"] != "operator-configured"):
        raise ValueError("invalid standalone observer provenance")
    check_target(record["configured_host"], record["configured_port"])
    if (check_endpoint(record["tcp_local"]) != check_endpoint(record["tcp_peer"])
            or record["tcp_peer"][1] != record["configured_port"]):
        raise ValueError("inconsistent standalone TCP endpoints")
    try:
        numeric = ipaddress.ip_address(record["configured_host"])
    except ValueError:
        # DNS resolution is local to the observer. The captured socket records
        # the chosen peer, without a subsequent resolver lookup during replay.
        return record
    if numeric.packed != ipaddress.ip_address(record["tcp_peer"][0]).packed:
        raise ValueError("configured numeric relay address differs from the connected peer")
    return record


@contextmanager
def connect_upstream(host, port, timeout, report):
    with socket.create_connection((host, port), timeout) as stream:
        # getpeername identifies the transport peer. The existing pinned client
        # authenticates the enclave in the application protocol.
        report["upstream_observer"] = check_upstream_observer({
            "configured_host": host,
            "configured_port": port,
            "tcp_local": list(stream.getsockname()),
            "tcp_peer": list(stream.getpeername()),
            "sample_clock_domain": "observer-host",
            "monotonic_clock": "CLOCK_MONOTONIC",
            "placement_evidence": "operator-configured",
        })
        yield stream


def configure_upstream(source, context, host, port):
    # session.py installs the collector's source path before invoking this adapter.
    from native_client_session import replace
    check_target(host, port)
    context["connect_upstream"] = partial(connect_upstream, host)
    return replace(source, 'socket.create_connection(("127.0.0.1",port),dev.observer._remaining(deadline))',
                   'connect_upstream(port,dev.observer._remaining(deadline),report)')
