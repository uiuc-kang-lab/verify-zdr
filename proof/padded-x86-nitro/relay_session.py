"""Check the native parent relay trace against the authenticated development session."""
import argparse
import json
import lzma
from pathlib import Path
import re
import tempfile

import replay_session as session

ARCHIVE = Path(__file__).resolve().parent / "relay-session"


def one(pattern, trace):
    matches = re.findall(pattern, trace, re.MULTILINE)
    if len(matches) != 1:
        raise ValueError(f"expected one match for {pattern}")
    return matches[0]


def copied(trace, source, target, expected):
    received = bytearray()
    sent = bytearray()
    calls = []
    eof = False
    for line in trace.splitlines():
        if line == "+++ exited with 0 +++":
            continue
        kind = line.partition("(")[0]
        if kind in {"socket", "setsockopt", "bind", "listen", "accept4", "connect",
                    "fcntl", "clone", "shutdown", "close"}:
            continue
        if kind not in {"recvfrom", "sendto"}:
            raise ValueError("unexpected traced relay syscall")
        match = re.fullmatch(
            r'(recvfrom|sendto)\(([^,]+), "((?:\\x[0-9a-f]{2})*)", (\d+), [^)]*\) = (\d+)', line
        )
        if match is None:
            raise ValueError("unrecognized relay socket call")
        call, descriptor, data, size, result = match.groups()
        calls.append((call, int(size), int(result)))
        data = bytes.fromhex(data.replace("\\x", ""))
        size, result = int(size), int(result)
        if result > size or eof:
            raise ValueError("unexpected transfer extent or transfer after EOF")
        if call == "recvfrom":
            if descriptor != source or len(data) != result:
                raise ValueError("unexpected receive descriptor or extent")
            received.extend(data)
            eof = result == 0
        else:
            if descriptor != target or len(data) != size:
                raise ValueError("unexpected send descriptor or extent")
            if data != received[len(sent):len(sent) + size]:
                raise ValueError("sent bytes differ from pending receive buffer")
            sent.extend(data[:result])
    if received != expected or sent != expected or not eof:
        raise ValueError("relay bytes or EOF differ from the public exchange")
    return calls


def transfers(archive, cid, receipt_bytes=36):
    if not 0<=receipt_bytes<=36:
        raise ValueError("invalid receipt forwarding extent")
    traces = {p.name.split(".")[2]: lzma.decompress(p.read_bytes()).decode()
              for p in archive.glob("relay.trace.*.xz")}
    if len(traces) != 2:
        raise ValueError("expected exactly two relay thread traces")
    [main] = [trace for trace in traces.values() if "accept4(" in trace]
    tcp = one(r"^accept4\(.*\) = (\d+<TCP:\[127\.0\.0\.1:\d+->127\.0\.0\.1:\d+\]>)$", main)
    vsock = one(rf"^connect\((\d+<socket:\[\d+\]>), "
                rf"\{{sa_family=AF_VSOCK, svm_cid={cid:#x}, svm_port=0x1388, svm_flags=0\}}, 16\) = 0$", main)

    def duplicate(fd):
        number = one(rf"^fcntl\({re.escape(fd)}, F_DUPFD_CLOEXEC, 3\) = (\d+){re.escape(fd[fd.index('<'):])}$", main)
        return number + fd[fd.index("<"):]

    child = traces[one(r"^clone\(.*CLONE_FILES.*CLONE_THREAD.*\) = (\d+)$", main)]
    frames = session.returns.frames((archive / "public-frames.bin").read_bytes())
    transfers_by_direction = {}
    for direction, trace, source, target in (
        ("client-to-service", child, duplicate(tcp), duplicate(vsock)),
        ("service-to-client", main, vsock, tcp),
    ):
        stream = b"".join(bytes.fromhex(f["wire_hex"]) for f in frames if f["direction"] == direction)
        if direction=="client-to-service" and receipt_bytes<36:
            stream = stream[:len(stream)-36+receipt_bytes]
            one(rf"^shutdown\({re.escape(target)}, SHUT_WR\)\s+= 0$",trace)
        transfers_by_direction[direction] = copied(trace, source, target, stream)
        for fd in (source, target):
            one(rf"^close\({re.escape(fd)}\)\s+= 0$", trace)
        one(r"^\+\+\+ exited with 0 \+\+\+$", trace)

    return transfers_by_direction


def route(archive, cid):
    return {direction: sum(n for call, _, n in calls if call == "sendto")
            for direction, calls in transfers(archive, cid).items()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("verifier", type=Path)
    parser.add_argument("verifier_sha256")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as d:
        work = Path(d)
        report = session.replay(work, args.verifier, args.verifier_sha256, session.observer(work), ARCHIVE)
        report["relay_bytes_per_endpoint"] = route(ARCHIVE, report["cid"])
        print(json.dumps(report, indent=2, sort_keys=True))
