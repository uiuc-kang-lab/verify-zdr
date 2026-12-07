"""Qualify the actual producer callback in the source tree of the padded build."""
from pathlib import Path
import hashlib
import json
import runpy

HERE=Path(__file__).resolve().parent
PROOF=HERE.parent
ROOT=PROOF.parent


def verify():
    build=PROOF/"padded-arm64/evidence.json"
    receipt=json.loads(build.read_bytes())
    for name,digest in receipt["inputs_sha256"].items():
        if hashlib.sha256((ROOT/name).read_bytes()).hexdigest()!=digest:
            raise ValueError("unsigned padded build input changed: "+name)
    service=ROOT/"tee/nitro/src/bin/service.rs"
    source=service.read_text()
    ordered=["let (mut stream, _) = listener.accept()?;","let fd = stream.as_raw_fd();",
             "workspace.producer(model.bytes(),|| {","let mut pfd=libc::pollfd { fd,events:libc::POLLRDHUP,revents:0 };",
             "let result=unsafe { libc::poll(&mut pfd,1,0) };",
             "result<0 || pfd.revents & (libc::POLLRDHUP|libc::POLLHUP|libc::POLLERR|libc::POLLNVAL)!=0",
             "protocol::serve_model(&mut stream,identity,&mut nsm,Box::new(NsmResolver),&mut producer)?;"]
    offsets=[source.index(item) for item in ordered]
    if offsets!=sorted(offsets) or any(source.count(item)!=1 for item in ordered):
        raise ValueError("service callback capture/return path differs")
    legacy=PROOF/"shared-responder-v2/handoff_poll.rs"
    if "rc<0 || (revents & 0x2038i16)!=0i16" not in legacy.read_text():
        raise ValueError("handoff poll projection changed")
    return [build,legacy,service,*(ROOT/p for p in receipt["inputs_sha256"])]
