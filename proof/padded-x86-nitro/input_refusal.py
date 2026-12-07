"""Observe the authenticated client closing its stream before its first request byte."""
import argparse
import hashlib
import json
import re
from pathlib import Path
import socket
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
CASES = {"zero-tokens": ("0", b"hello"), "invalid-utf8": ("2", b"hell\xff")}


def observe(case, client, policy, port, out):
    from capture import dev, local
    sys.path.insert(0, str(HERE.parent / "padded-successor-nitro"))
    from interrupt_session import frame
    tokens, prompt = CASES[case]
    dev.check_client(client.read_bytes())
    out.mkdir()
    data = policy.read_bytes()
    (out / "policy.json").write_bytes(data)
    end = time.monotonic() + 240
    log = local.tcp.Log()
    report = dict(case=case, client_sha256=dev.ELF_SHA, policy_sha256=hashlib.sha256(data).hexdigest())
    with tempfile.TemporaryDirectory() as tmp, socket.socket() as listener:
        listener.bind(("127.0.0.1", 0))
        listener.listen(1)
        address = f"127.0.0.1:{listener.getsockname()[1]}"
        tb_log = Path(tmp) / "input-blocks.log"
        with subprocess.Popen(["qemu-aarch64", "-d", "exec,nochain", "-dfilter",
                               "0x39a898..0x39aaf0,0x3a653c..0x3a65ff", "-D", tb_log,
                               client, policy, address, tokens],
                              stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as child:
            try:
                child.stdin.write(prompt)
                child.stdin.close()
                child.stdin = None
                with dev.observer._accept_child(listener, child, end) as peer, socket.create_connection(
                        ("127.0.0.1", port), dev.observer._remaining(end)) as upstream:
                    client_leg = local.ClientPeer(peer, child, log, end)
                    relay = local.tcp.ObservedSocket(upstream, local.tcp.RELAY, log, end)
                    with (out / "public-frames.bin").open("xb") as stream:
                        for i in range(4):
                            src, dst = (relay, client_leg) if i % 2 else (client_leg, relay)
                            packet = frame(src, i, end)
                            stream.write(packet)
                            if i == 1:
                                report["offer_observed_at"] = dev.observer._unix_second()
                                dev.padded.check_identity(data, packet[4:])
                            if i == 2:
                                report["first_flight_observed_at"] = dev.observer._unix_second()
                            dst.sendall(packet)
                    dev.observer._expect_eof(client_leg, end)
                    output, err = child.communicate(timeout=dev.observer._remaining(end))
                    if (child.returncode, output, err) != (1, b"", b"nitro-client: request failed\n"):
                        raise ValueError("different client outcome")
                    # Retain only translated guest block addresses in the selected routines.
                    blocks = []
                    for line in tb_log.read_text().splitlines():
                        match = re.match(r"Trace \d+: 0x[0-9a-f]+ \[[0-9a-f]+/([0-9a-f]+)/", line)
                        if match:
                            pc = int(match[1],16)
                            if 0x39a898 <= pc <= 0x39aaf0 or 0x3a653c <= pc <= 0x3a65ff:
                                blocks.append(hex(pc))
                    report["input_block_entries"] = blocks
                    report.update(client_exit=1, stdout_bytes=len(output), diagnostic=err.decode(),
                                  ownership_checks=client_leg.checked, request_probe="EOF")
            finally:
                if child.poll() is None:
                    child.kill()
    for name, record in (("summary", report), ("socket-returns", log.archive())):
        (out / (name + ".json")).write_text(json.dumps(record, indent=2) + "\n")


def launch(case, bundle, out):
    source = (HERE / "host_capture.py").read_text()
    for old, new in (
        ("additional_pages=262 if cut else 512", "additional_pages=262"),
        ("memory_mib=4620 if cut else 5120", "memory_mib=4620"),
        ("'prompt':'hello','token_limit':2", f"'case':{case!r}"),
        ("'proof/padded-x86-nitro/capture.py',", f"'proof/padded-x86-nitro/input_refusal.py','observe',{case!r},"),
        ("report['answer']=check['answer']", "report['request_probe']=check['request_probe']"),
        ("check['receipt_matches_observed_response'] and check['client_exit']==0",
         "check['request_probe']=='EOF' and check['client_exit']==1"),
    ):
        if source.count(old) != 1:
            raise ValueError("changed launch collector")
        source = source.replace(old, new)
    with tempfile.TemporaryDirectory() as tmp:
        entry = Path(tmp) / "session.py"
        entry.write_text(f"import sys\nsys.path.insert(0,{str(HERE)!r})\n" + source)
        subprocess.run([sys.executable, "-B", entry, bundle, out], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="mode", required=True)
    for name in ("launch", "observe"):
        cmd = sub.add_parser(name)
        cmd.add_argument("case", choices=CASES)
        if name == "launch":
            cmd.add_argument("bundle", type=Path)
        else:
            cmd.add_argument("client", type=Path)
            cmd.add_argument("policy", type=Path)
            cmd.add_argument("port", type=int)
        cmd.add_argument("out", type=Path)
    args = vars(parser.parse_args())
    mode = args.pop("mode")
    (launch if mode == "launch" else observe)(**args)
