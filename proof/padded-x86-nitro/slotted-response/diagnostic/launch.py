"""Trace one original relay and receive the diagnostic record after guest stream close."""
import argparse
from pathlib import Path
import socket
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ARTICLE = HERE.parents[1]
sys.path.insert(0, str(ARTICLE))
import native_client_session as native


def launch(bundle, client, out, case):
    import json
    image = json.loads((HERE / "image-evidence.json").read_bytes())
    if native.sha(bundle / "service.eif") != image["image_sha256"] or (
            native.sha(bundle / "client-policy.json") != native.sha(HERE / "policy.json")):
        raise ValueError("different diagnostic image or policy")
    native.selected_client(client)
    src = (ARTICLE / "host_capture.py").read_text()
    trace = '["strace","-ff","-ttt","-T","-yy","-s","0","-o",str(out/"relay.trace"),' \
            '"-e","trace=recvfrom,sendto,connect,accept4",relay,addr,str(cid)]'
    for old, new in [
        ("additional_pages=262 if cut else 512", "additional_pages=262"),
        ("memory_mib=4620 if cut else 5120", "memory_mib=4620"),
        ("relay_command = [relay,addr,str(cid)]", "relay_command = " + trace),
        ("'/tmp/v2-replay/measured-client:/client:ro'", repr(str(client.resolve()) + ":/client:ro")),
        ("'proof/padded-x86-nitro/capture.py',", repr(str(HERE.relative_to(ARTICLE.parents[1]) / "capture.py")) + "," + repr(case) + ","),
        ("result.check_returncode()", """diagnostic.settimeout(15)
        peer, addr = diagnostic.accept()
        with peer:
            if addr[0] != cid: raise ValueError("unexpected diagnostic CID")
            peer.settimeout(5)
            with peer.makefile("rb") as stream:
                packet = stream.read(33)
            if len(packet) != 32: raise ValueError("unexpected diagnostic record length")
            (out/'guest-clock.bin').write_bytes(packet)
            (out/'diagnostic-peer.json').write_text(json.dumps(addr))
        result.check_returncode()"""),
        ("report['answer']=check['answer']", "report.update(answer=check['answer'], prompt=check['prompt'], case=check['case'])"),
        ("check['receipt_matches_observed_response'] and check['client_exit']==0",
         "(check['case']=='cancel' or (check['receipt_forwarded'] and check['client_exit']==0))"),
    ]:
        src = native.replace(src, old, new)
    with socket.socket(socket.AF_VSOCK, socket.SOCK_STREAM) as listener, tempfile.TemporaryDirectory() as temp:
        listener.bind((socket.VMADDR_CID_ANY, 5051))
        listener.listen(1)
        host = Path(temp) / "host.py"
        host.write_text(f'import sys,socket\nsys.path.insert(0,{str(ARTICLE)!r})\n'
                        f'diagnostic=socket.socket(fileno={listener.fileno()})\n' + src)
        subprocess.run([sys.executable, "-B", host, bundle, out], pass_fds=(listener.fileno(),), check=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    for arg in ("bundle", "client", "out"):
        cli.add_argument(arg, type=Path)
    cli.add_argument("case", choices=("short", "long", "cancel", "slow-reader"))
    args = cli.parse_args()
    launch(args.bundle.resolve(), args.client.resolve(), args.out.resolve(), args.case)
