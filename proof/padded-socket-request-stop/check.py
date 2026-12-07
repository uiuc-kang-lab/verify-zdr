"""Prove the original pooled request stop paths, retaining concrete abstract-I/O call labels."""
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
spec=importlib.util.spec_from_file_location("pooled_completion",PROOF/"padded-socket-completion/check.py")
prior=importlib.util.module_from_spec(spec)
spec.loader.exec_module(prior)
once=prior.once
sha=prior.sha


def install(lib):
    route=lib.with_name("socket_route.rs")
    body=route.read_text()
    anchor="ensures final(self).sockets().1.observed()==old(self).sockets().1.observed(),"
    body=once(body,anchor,anchor+"""
            stop_trace::trace(*old(self),*final(self)),
            ok==(stop_trace::cause(*old(self),*final(self)) is Complete),""")
    anchor="        let used=self.spent;"
    body=once(body,anchor,"""        let ghost c=self.client.log();let ghost j=self.service.log();
        let ghost before=self.client.observed();let ghost start=self.service.received();
        proof {
            assert(self.wire().take(0) =~= Seq::<u8>::empty());
            assert(self.client.observed().skip(before.len() as int) =~= Seq::<u8>::empty());
            assert(self.service.received().skip(start.len() as int) =~= Seq::<u8>::empty());
        }
"""+anchor)
    anchor="if !self.client.write_all(&self.frame) || !self.client.flush() || !self.service.read_exact(received){return false;}"
    body=once(body,anchor,"""if !self.client.write_all(&self.frame){
            proof {
                let n=choose|n:int| 0<=n<=self.frame@.len() && self.client.observed()==before+self.frame@.take(n);
                assert(self.client.observed().skip(before.len() as int) =~= self.frame@.take(n));
                assert(self.client.log().skip(c.len() as int) =~= seq![self.client.log().last()]);
            }
            return false;
        }
        assert(self.client.observed().skip(before.len() as int) =~= self.frame@);
        assert(self.frame@.take(self.frame.len() as int) =~= self.frame@);
        let ghost wrote=confined_boundary::effects::Call::Write(self.frame@,self.frame@,true);
        assert(self.client.log()==c.push(wrote));
        let flushed=self.client.flush();
        assert(self.client.log()==c.push(wrote).push(confined_boundary::effects::Call::Flush(flushed)));
        assert(self.client.log().skip(c.len() as int) =~= seq![wrote,confined_boundary::effects::Call::Flush(flushed)]);
        if !flushed{
            assert(stop_trace::cause(*old(self),*self) is FlushReturnedFalse);
            return false;
        }
        let ok=self.service.read_exact(received);
        proof {
            let n=choose|n:int| 0<=n<=received@.len() && (ok==(n==received@.len())) && self.service.received()==start+received@.take(n);
            assert(self.service.received().skip(start.len() as int) =~= received@.take(n));
            assert(self.service.log().skip(j.len() as int) =~= seq![self.service.log().last()]);
        }
        assert(self.service.received()==start+self.service.received().skip(start.len() as int));
        let ghost seen=self.service.received().skip(start.len() as int);
        assert(self.service.log()==j.push(confined_boundary::effects::Call::Read(self.frame.len() as nat,seen,ok)));
        if !ok{
            assert(seen.len()<self.frame.len());
            assert(stop_trace::cause(*old(self),*self) is ShortRead);
            return false;
        }""")
    route.write_text(body+"\n#[cfg(verus_keep_ghost)] #[path=\"stop_trace.rs\"] pub mod stop_trace;\n")
    article=lib.with_name("stop_trace.rs")
    article.write_bytes((HERE/"trace.rs").read_bytes())
    comp=lib.with_name("socket_completion.rs")
    body=comp.read_text()
    tag="    pub closed spec fn at(&self)"
    body=once(body,tag,"    pub closed spec fn stopped_route(&self)->Route<I,J>{self.route}\n"+tag)
    anchor="traffic::<I,J,D>(r,out),"
    body=once(body,anchor,anchor+"""
        out.at()==Stage::RequestStopped ==> super::stop_trace::trace(r,out.route) && *final(h)==*old(h)
            && *final(x)==*old(x) && out.private().is_none(),""")
    anchor="&&& traffic::<I,J,D>(r,v)"
    body=once(body,anchor,anchor+"""
                &&& (v.at()==Stage::RequestStopped ==> super::stop_trace::trace(r,v.stopped_route()) &&
                    *final(h)==*old(h) && final(self).exchange()==old(self).exchange() && v.private().is_none())""")
    comp.write_text(body)
    return route,article


def check(exports,work):
    lib,_,pins=prior.stage(exports,work)
    route,article=install(lib)
    receipt=prior.HERE/"evidence.json"
    for n,h in json.loads(receipt.read_bytes())["inputs_sha256"].items():
        if sha(ROOT/n)!=h:raise ValueError(n)
    pins+=[receipt,HERE/"check.py",HERE/"trace.rs"]
    hashes={str(p.relative_to(ROOT)):sha(p) for p in pins}
    flags=[os.environ["ZDR_VERUS"],"--num-threads","1","--rlimit","50","--triggers-mode","silent",
           "--import",f"confined_boundary={exports}/confined_boundary.vir","--extern",
           f"confined_boundary={exports}/libconfined_boundary.rlib","--crate-type","rlib"]
    def run(opts):
        return subprocess.run([*flags,*opts,lib],cwd=work,text=True,capture_output=True,timeout=350)
    good=run(["--no-cheating","--compile"])
    count=re.search(r"verification results:: (\d+) verified, 0 errors",good.stdout)
    if good.returncode or not count:raise ValueError(good.stdout+good.stderr)
    originals={f:f.read_text() for f in (article,route)}
    controls=[
        ("claim_short_write_always_strict",article,"Cause::WriteReturnedFalse=>d.log()","Cause::WriteReturnedFalse=>sent.len()<frame.len() && d.log()"),
        ("suppress_flush_label",article,"wrote.push(Call::Flush(false))","wrote.push(Call::Flush(true))"),
        ("accept_different_received_frame",route,"policy::same_bytes(received,&self.frame)","true"),
    ]
    for name,file,a,b in controls:
        file.write_text(once(originals[file],a,b))
        bad=run(["--verify-only-module","socket_route","--verify-function","Route::transfer"])
        if bad.returncode!=1 or not re.search("error: (postcondition not satisfied|assertion failed)",bad.stderr):
            raise ValueError(name+bad.stdout+bad.stderr)
        file.write_text(originals[file])
    if any(sha(ROOT/n)!=h for n,h in hashes.items()):raise ValueError("changed input")
    return dict(verified=int(count[1]),rejected_changes=[c[0] for c in controls],inputs_sha256=hashes)


if __name__=="__main__":
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(sys.argv[1]).resolve(),Path(tmp)),indent=2,sort_keys=True))
