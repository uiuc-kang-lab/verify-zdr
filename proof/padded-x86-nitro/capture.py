"""Collect one padded session on an emulated measured client and a local TCP relay."""
import argparse
import hashlib
import json
from pathlib import Path
import socket
import subprocess
import sys
import time

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"padded-client-successor"))
sys.path.insert(0,str(HERE.parent/"v2-arm64"))
import dev_session as dev
import local_receipt as local


def capture(client, policy, port, output, *, client_sha256=dev.ELF_SHA, launcher=("qemu-aarch64",), peer_factory=None):
    data = client.read_bytes()
    if client_sha256 == dev.ELF_SHA:
        dev.check_client(data)
    elif hashlib.sha256(data).hexdigest() != client_sha256:
        raise ValueError("different selected client")
    output.mkdir(exist_ok=False)
    data=policy.read_bytes()
    (output/"policy.json").write_bytes(data)
    deadline=time.monotonic()+240
    report={"client_sha256":client_sha256,"policy_sha256":hashlib.sha256(data).hexdigest(),
            "observed_payload_bytes":{},"prompt":"hello","token_limit":2}
    trace=local.tcp.Log()
    with socket.socket() as listener:
        listener.bind(("127.0.0.1",0))
        listener.listen(1)
        address=f"127.0.0.1:{listener.getsockname()[1]}"
        with subprocess.Popen([*launcher,client,policy,address,"2"],stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,stderr=subprocess.PIPE) as child:
            try:
                child.stdin.write(b"hello")
                child.stdin.close()
                child.stdin=None
                with dev.observer._accept_child(listener,child,deadline) as peer:
                    listener.close()
                    with socket.create_connection(("127.0.0.1",port),dev.observer._remaining(deadline)) as upstream:
                        local_peer=(local.ClientPeer(peer,child,trace,deadline) if peer_factory is None
                                    else peer_factory(peer,child,trace,deadline))
                        relay=local.tcp.ObservedSocket(upstream,local.tcp.RELAY,trace,deadline)
                        with (output/"public-frames.bin").open("x+b") as stream:
                            dev.forward(local_peer,relay,deadline,data,stream,report)
                        stdout,err=child.communicate(timeout=dev.observer._remaining(deadline))
                        if child.returncode or stdout!=b"Hello!":
                            raise ValueError(f"unexpected public response: {stdout!r}, {err!r}")
                        dev.observer._expect_eof(local_peer,deadline)
                        report.update(answer=stdout.decode(), client_exit=child.returncode,
                                      ownership_checks=local_peer.checked)
            finally:
                if child.poll() is None: child.kill()
    (output/"socket-returns.json").write_text(json.dumps(trace.archive(),indent=2)+"\n")
    (output/"summary.json").write_text(json.dumps(report,indent=2)+"\n")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("client",type=Path)
    p.add_argument("policy",type=Path)
    p.add_argument("port",type=int)
    p.add_argument("output",type=Path)
    args=p.parse_args()
    capture(args.client,args.policy,args.port,args.output)
