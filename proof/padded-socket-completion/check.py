"""Verify the full return on the enrolled connection and independently scheduled receipt confirmation."""
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
PROOF=HERE.parent
spec=importlib.util.spec_from_file_location("socket_enrollment",PROOF/"padded-socket-enrollment/check.py")
socket=importlib.util.module_from_spec(spec)
spec.loader.exec_module(socket)
sha=socket.sha
once=socket.service.once


def append(lib):
    article=lib.with_name("socket_completion.rs")
    article.write_bytes((HERE/"completion.rs").read_bytes())
    with lib.with_name("socket_route.rs").open("a") as f:
        f.write('\n#[path="socket_completion.rs"] pub mod completion;\n')
    return article


def stage(exports,work):
    lib,registry,pins=socket.exchange.stage(exports,work)
    route=socket.install(lib)
    body=route.read_text()
    body=once(body,"ensures final(self).owner()==old(self).owner()",'''ensures final(self).sockets().1.observed()==old(self).sockets().1.observed(),
            final(self).sockets().0.received()==old(self).sockets().0.received(),
            final(self).owner()==old(self).owner()''')
    body=once(body,"&&& !route.spent()","&&& final(x).requests().len()==old(x).requests().len()+1\n            &&& !route.spent()")
    route.write_text(body)
    ret=lib.with_name("protected_comparison.rs")
    anchor='ensures ({\n        let v=addressed::poll'
    ret.write_text(once(ret.read_text(),anchor,'''ensures effects::extension(old(io).observed(),final(io).observed(),effects::frame(D::digest(wire@.skip(4))@)),
        ({
        let v=addressed::poll'''))
    frame="confined_boundary::effects::frame(D::digest(wire@.skip(4))@)"
    empty=f"proof {{assert({frame}.take(0) =~= Seq::<u8>::empty());}}\n    "
    anchor="if held.address.attempt!=a.attempt"
    ret.write_text(once(ret.read_text(),anchor,empty+anchor))
    checked_receipt=lib.with_name("receipt.rs")
    anchor="ensures final(io).observed()==old(io).observed(),"
    checked_receipt.write_text(once(checked_receipt.read_text(),anchor,anchor+
        "old(io).received().is_prefix_of(final(io).received()) && final(io).received().len()<=old(io).received().len()+36,"))
    reg=registry.read_text()
    anchor="if a.socket>=self.seats.len(){return None;}"
    reg=once(reg,anchor,empty+anchor)
    def receipt_claim(arg):
        return f"""confined_boundary::effects::extension(old(io).observed(),final(io).observed(),confined_boundary::effects::frame(D::digest({arg}@.skip(4))@)),
            out matches Some(m) ==> m@==old(self).state().0.awaiting_receipt[addressed::key(a)].record &&
                final(io).observed()==old(io).observed()+confined_boundary::effects::frame(D::digest({arg}@.skip(4))@),
            """
    for anchor,arg in [("!old(self).pending(a) ==> *final(self)","wire"),("!old(self).pending(a) ==> out.is_none()","frame")]:
        reg=once(reg,anchor,receipt_claim(arg)+anchor)
    reg=once(reg,"ensures final(self).valid(),!final(self).queued(a).is_some()", "ensures final(self).requests().len()==old(self).requests().len(), final(self).valid(),!final(self).queued(a).is_some()")
    registry.write_text(reg)
    pins+=[socket.HERE/"evidence.json",socket.HERE/"check.py",HERE/"completion.rs",HERE/"check.py"]
    for f,h in json.loads((socket.HERE/"evidence.json").read_bytes())["inputs_sha256"].items():
        if sha(ROOT/f)!=h:raise ValueError(f)
    return lib,append(lib),pins


def verify(exports,work):
    lib,article,pins=stage(exports,work)
    hashes={str(p.relative_to(ROOT)):sha(p) for p in pins}
    flags=[os.environ["ZDR_VERUS"],"--num-threads","1","--rlimit","50","--triggers-mode","silent",
           "--import",f"confined_boundary={exports}/confined_boundary.vir","--extern",
           f"confined_boundary={exports}/libconfined_boundary.rlib","--crate-type","rlib"]
    def run(opts):
        return subprocess.run([*flags,*opts,lib],cwd=work,text=True,capture_output=True,timeout=350)
    good=run(["--no-cheating","--compile"])
    count=re.search(r"verification results:: (\d+) verified, 0 errors",good.stdout)
    if good.returncode or not count:raise ValueError(good.stdout+good.stderr)
    source=article.read_text()
    changes=[
        ("poll_with_saved_server_bytes","drive","if !confined_boundary::policy::same_bytes(&actual,&wire)","if false"),
        ("confirm_different_frame","Confirmation::confirm","service,&self.wire","service,&[0;4]"),
        ("ignore_selected_attempt","Pool::run"," || r.address.attempt!=a.attempt",""),
    ]
    for name,fn,before,after in changes:
        article.write_text(once(source,before,after))
        bad=run(["--verify-only-module","socket_route::completion","--verify-function",fn])
        if bad.returncode!=1 or not re.search("error: (assertion failed|postcondition not satisfied|precondition not satisfied)",bad.stderr):
            raise ValueError(name+bad.stdout+bad.stderr)
    if any(sha(ROOT/n)!=h for n,h in hashes.items()):raise ValueError("changed input")
    return dict(verified=int(count[1]),rejected_changes=[c[0] for c in changes],inputs_sha256=hashes)


if __name__=="__main__":
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(verify(Path(sys.argv[1]).resolve(),Path(tmp)),sort_keys=True,indent=2))
