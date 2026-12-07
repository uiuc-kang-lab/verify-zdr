"""Sample the observer socket before and after releasing the client's five input bytes."""
import argparse
import array
import errno
import fcntl
import json
from pathlib import Path
import select
import socket
import subprocess
import sys
import tempfile
import termios
import time

HERE = Path(__file__).resolve().parent


def sample(stream, wait_ms):
    poller = select.poll()
    poller.register(stream, select.POLLIN | select.POLLRDHUP)
    start = time.monotonic_ns()
    rows = poller.poll(wait_ms)
    mask = rows[0][1] if rows else 0
    polled = time.monotonic_ns()
    count = array.array("i", [0])
    fcntl.ioctl(stream, termios.FIONREAD, count, True)
    counted = time.monotonic_ns()
    # Python's timeout-mode recv would poll internally. Use a nonblocking
    # socket for the peek, then restore the collector's original timeout.
    timeout = stream.gettimeout()
    stream.setblocking(False)
    try:
        value = stream.recv(1, socket.MSG_PEEK)
        peek = value.hex() if value else "EOF"
    except BlockingIOError as exc:
        if exc.errno != errno.EAGAIN:
            raise
        peek = "EAGAIN"
    finally:
        stream.settimeout(timeout)
    return dict(start=start, polled=polled, counted=counted, finished=time.monotonic_ns(),
                poll_mask=mask, queued=count[0], peek=peek)


def stage(source, old, new):
    if source.count(old) != 1:
        raise ValueError("collector changed at " + old)
    return source.replace(old, new)


def observe(case, client, policy, port, out):
    from capture import local
    rows = []
    class GatedPeer(local.ClientPeer):
        def sendall(self, data):
            super().sendall(data)
            if self.checked == ["offer", "second"]:
                rows.append(sample(self.stream, 0))
                self.child.stdin.write(b"hello" if case=="accepted" else b"hell\xff")
                self.child.stdin.close()
                self.child.stdin = None
                rows.append(sample(self.stream, 30000))
    positive = case == "accepted"
    path = HERE / ("capture.py" if positive else "input_refusal.py")
    source = stage(path.read_text(), "local.ClientPeer(peer,", "GatedPeer(peer,")
    first = "                child.stdin.write(" + ('b"hello")' if positive else 'prompt)')
    source = stage(source, first+"\n                child.stdin.close()\n                child.stdin"+
                   ("=None" if positive else " = None"), "")
    ns = dict(__file__=str(path), __name__="staged_capture", GatedPeer=GatedPeer)
    exec(compile(source, str(path), "exec"), ns)
    if positive:
        ns["capture"](client,policy,port,out)
    else:
        ns["observe"]("invalid-utf8",client,policy,port,out)
    (out/"readiness.json").write_text(json.dumps(rows,indent=2)+"\n")


def launch(case, bundle, out):
    base = (HERE/"host_capture.py").read_text()
    base=stage(base,"additional_pages=262 if cut else 512","additional_pages=262")
    base=stage(base,"memory_mib=4620 if cut else 5120","memory_mib=4620")
    if case!="accepted":
        base=stage(base,"'prompt':'hello','token_limit':2","'case':'invalid-utf8'")
        base=stage(base,"report['answer']=check['answer']","report['request_probe']=check['request_probe']")
        base=stage(base,"check['receipt_matches_observed_response'] and check['client_exit']==0",
                   "check['request_probe']=='EOF' and check['client_exit']==1")
    base=stage(base,"'proof/padded-x86-nitro/capture.py',",repr("proof/padded-x86-nitro/readiness_capture.py")+",'observe',"+repr(case)+",")
    with tempfile.TemporaryDirectory() as tmp:
        entry=Path(tmp)/"host.py"
        entry.write_text(f"import sys\nsys.path.insert(0,{str(HERE)!r})\n"+base)
        subprocess.run([sys.executable,"-B",entry,bundle,out],check=True)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    sub=cli.add_subparsers(dest="mode",required=True)
    for mode in ("observe","launch"):
        cmd=sub.add_parser(mode)
        cmd.add_argument("case",choices=("accepted","invalid-utf8"))
        if mode=="launch":
            cmd.add_argument("bundle",type=Path)
        else:
            cmd.add_argument("client",type=Path)
            cmd.add_argument("policy",type=Path)
            cmd.add_argument("port",type=int)
        cmd.add_argument("out",type=Path)
    args=vars(cli.parse_args())
    (launch if args.pop("mode")=="launch" else observe)(**args)
