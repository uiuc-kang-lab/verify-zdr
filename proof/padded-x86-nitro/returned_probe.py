"""Check the completed-read comparison and exercise native TCP one-byte returns."""
import argparse
import errno
import hashlib
import json
import os
from pathlib import Path
import re
import socket
import subprocess
import sys
import tempfile

import pending_probe
import interrupted_probe

HERE = Path(__file__).resolve().parent
READER = HERE.parent / "stopped-committed-reader/observer.rs"


ARCHIVE = HERE / "readiness-accepted/public-frames.bin"
EVIDENCE = HERE / "readiness-evidence.json"


def request_header():
    wire = ARCHIVE.read_bytes()
    accepted = json.loads(EVIDENCE.read_bytes())["accepted"]
    if hashlib.sha256(wire).hexdigest() != accepted["archive_sha256"][ARCHIVE.name]:
        raise ValueError("different accepted launch capture")
    offset = 0
    headers = []
    for name in ("challenge", "offer", "first", "second", "request", "response", "receipt"):
        size = accepted["payload_lengths"][name]
        header = wire[offset:offset + 4]
        if len(header) != 4 or int.from_bytes(header, "big") != size:
            raise ValueError("frame length mismatch")
        headers.append(header)
        offset += 4 + size
    if offset != len(wire) or len(headers) != 7 or headers[4][0] != 0:
        raise ValueError("unexpected request framing")
    return headers[4]


def native():
    header = request_header()
    with socket.socket() as server:
        server.bind(("127.0.0.1", 0))
        server.listen()
        with socket.create_connection(server.getsockname()) as writer, server.accept()[0] as reader:
            reader.setblocking(False)
            flags = socket.MSG_PEEK
            try:
                reader.recv(1, flags)
            except BlockingIOError as exc:
                if exc.errno != errno.EAGAIN:
                    raise
            else:
                raise ValueError("missing empty-open return")
            writer.sendall(header)
            reader.setblocking(True)
            if reader.recv(1, flags) != b"\0" or reader.recv(4, socket.MSG_WAITALL) != header:
                raise ValueError("different fixed header")
            writer.shutdown(socket.SHUT_WR)
            if reader.recv(1, flags) != b"":
                raise ValueError("missing EOF")


RUNNER = """
fn main() {
    let raw:i64=std::env::args().nth(1).unwrap().parse().unwrap();
    if std::env::args().nth(2).as_deref()==Some("restore") {
        println!("{}",match restore_x86(raw) {Some(true)=>"restart", Some(false)=>"EINTR", None=>"unclassified"});
        return;
    }
    match classify(raw) {
        Some(ResultAtCut::Byte(b))=>println!("{b:02x}"), Some(ResultAtCut::Eof)=>println!("EOF"),
        Some(ResultAtCut::WouldBlock)=>println!("EAGAIN"), None=>println!("unclassified"),
    }
}
"""


def verify(work):
    reader = READER.read_text().split("verus! {", 1)[1].split("pub struct Row {", 1)[0]
    adaptive = (HERE / "readiness_application.rs").read_text()
    adaptive = adaptive[adaptive.index("pub enum Mark"):adaptive.index("// Stop certifying")]
    baseline = "use vstd::prelude::*;\nverus! {" + reader + (HERE / "readiness.rs").read_text() + adaptive
    source = (HERE / "returned_probe.rs").read_text()
    path = work / "comparison.rs"

    def run(article):
        path.write_text(baseline + article + "}\n" + RUNNER)
        return subprocess.run([os.environ["ZDR_VERUS"], "--no-cheating", "--compile",
                               "--triggers-mode", "silent", path], cwd=work, capture_output=True, text=True)

    good = run(source)
    if good.returncode:
        raise ValueError(good.stderr)
    verified = int(re.search(r"(\d+) verified, 0 errors", good.stdout)[1])
    controls = {"erase_outer_signal_frame": ("insert(t,frames.drop_last())","insert(t,seq![])"),
                "turn_interruption_into_restart": ("frames.last(),retry)", "frames.last(),true)"),
                "forget_other_pending_calls": ("outcome(c)),m.remove(t)", "outcome(c)),Map::empty()"),
                "accept_crossed_route": (" && m[t]==r && at_return", " && at_return"),
                "assume_any_leading_byte": (" && l.sent[l.used as int]==0u8", ""),
                "map_would_block_to_eof": ("ReturnClass::Again=>ResultAtCut::WouldBlock",
                                           "ReturnClass::Again=>ResultAtCut::Eof")}
    for name, (before, after) in controls.items():
        if source.count(before) != 1:
            raise ValueError(name)
        failed = run(source.replace(before, after))
        if failed.returncode != 1 or "assertion failed" not in failed.stderr:
            raise ValueError(name + failed.stderr)
    return verified, sorted(controls)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--native-child", action="store_true")
    cli.add_argument("--pending-child", action="store_true")
    cli.add_argument("--signal-child", choices=("interrupt", "restart"))
    args = cli.parse_args()
    if args.signal_child:
        print(json.dumps(interrupted_probe.exercise(request_header(), args.signal_child == "restart")))
        return
    if args.pending_child:
        print(json.dumps(pending_probe.exercise(request_header())))
        return
    if args.native_child:
        native()
        return
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        verified, controls = verify(work)
        trace = work / "returns"
        subprocess.run(["strace", "-qq", "-e", "trace=recvfrom", "-e", "raw=recvfrom", "-o", trace,
                        sys.executable, "-B", __file__, "--native-child"], check=True)
        # Raw mode keeps the user buffer opaque. Match the same fd, size and
        # flags on each peek, and require the intervening drain on that fd.
        pattern = r"recvfrom\((0x[0-9a-f]+), 0x[0-9a-f]+, (0x[0-9a-f]+), (0x[0-9a-f]+), 0, 0\)\s+= (\S+)(?: (\w+).*)?"
        calls = [re.fullmatch(pattern, line) for line in trace.read_text().splitlines()]
        if len(calls) != 4 or not all(calls) or len({m[1] for m in calls}) != 1:
            raise ValueError(trace.read_text())
        rows = [(int(m[2], 16), int(m[3], 16), m[5] if m[4] == "-1" else int(m[4], 0)) for m in calls]
        if rows != [(1, socket.MSG_PEEK, "EAGAIN"), (1, socket.MSG_PEEK, 1),
                    (4, socket.MSG_WAITALL, 4), (1, socket.MSG_PEEK, 0)]:
            raise ValueError(str(rows))
        predicted = []
        for _, flags, ret in rows:
            if flags == socket.MSG_PEEK:
                raw = -errno.EAGAIN if ret == "EAGAIN" else ret
                predicted.append(subprocess.check_output([work / "comparison", str(raw)], text=True).strip())
        if predicted != ["EAGAIN", "00", "EOF"]:
            raise ValueError(str(predicted))
        pending = pending_probe.replay(work, __file__, work / "comparison")
        signals = (interrupted_probe.replay(work, __file__, work / "comparison")
                   if os.uname().machine == "x86_64" else {"status": "requires x86_64 signal-return ABI"})
        files = [Path(interrupted_probe.__file__), Path(__file__), Path(pending_probe.__file__), READER, ARCHIVE, EVIDENCE, *(HERE / name for name in
                 ("readiness_application.rs", "readiness.rs", "returned_probe.rs"))]
        print(json.dumps(dict(verified=verified, controls=controls, architecture=os.uname().machine,
                              signals=signals, pending=pending, request_header=request_header().hex(), calls=rows, reconstructed=predicted, sources={p.name:hashlib.sha256(p.read_bytes()).hexdigest()
                                                  for p in files}), indent=2))


if __name__ == "__main__":
    main()
