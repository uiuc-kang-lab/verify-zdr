"""Verify routing and replay of the permitted cancellation observations."""
import argparse
from pathlib import Path
import hashlib
import json
import os
import re
import tempfile
import sys

import check_scheduled_external as scheduled
fixed=scheduled.fixed
HERE=fixed.HERE;ROOT=fixed.ROOT
NATIVE=ROOT/"proof/model-decoder"
PREVIOUS="88470ceca7f4e516c2d011fa88e323080030df8d02ba06d69a1622478a9c2baa"
NATIVE_RECEIPT="bfae14bfaf57b63d64fb1d6d28839b0d3cb8cc716996e8182a88ef2fb08ffa36"
once=scheduled.once


def stage(work):
    prev=HERE/"scheduled_external_evidence.json";fixed.check_hash(prev,PREVIOUS)
    receipt=json.loads(prev.read_bytes())
    for n,h in receipt["inputs_sha256"].items():fixed.check_hash(ROOT/n,h)
    root,prod,lib=scheduled.stage(work)
    for n,h in receipt["staged_sha256"].items():fixed.check_hash(work/n,h)
    polls=lib.with_name("scheduled_external_polls.rs")
    x=polls.read_text()
    x=once(x,"    spec fn ready(&self)->bool;","    open spec fn lane(&self)->Option<(usize,usize,usize)>{None}\n    spec fn ready(&self)->bool;")
    x=once(x,"ensures final(self).ready(),final(self).plan()", "ensures final(self).lane()==old(self).lane(),final(self).ready(),final(self).plan()")
    x=once(x,"    pub closed spec fn start(&self)","""    pub closed spec fn lane(&self)->Option<(usize,usize,usize)>{self.source.lane()}
    pub closed spec fn issuer(&self)->S {self.source}
    pub proof fn issuer_law(&self) requires self.valid(), ensures self.issuer().ready(),self.issuer().lane()==self.lane(),self.issuer().events()==self.issued(),{}
    pub closed spec fn start(&self)""")
    x=once(x,"self.valid() && self.plan()==old.plan()","self.valid() && self.lane()==old.lane() && self.plan()==old.plan()")
    x=once(x,"ensures q.valid(),q.state()==Phase::Active","ensures q.lane()==source.lane(),q.valid(),q.state()==Phase::Active")
    polls.write_text(x)
    origin=(HERE/"poll_observations.rs").read_text()
    root.with_name("poll_observations.rs").write_text(origin)
    x=root.read_text()
    body=x.split("impl ExternalReady {    /// Each actual",1)
    if len(body)!=2:
        start=x.index("    pub fn answer_scheduled<")
        body=x[start:].rsplit("\n}\n}",1)[0]
    else: body="    /// Each actual"+body[1].rsplit("\n}\n}",1)[0]
    body=once(body,"answer_scheduled<'a,K:Aead,D:Digest,S:NextPoll>(mut self","answer_observed<'a,K:Aead,D:Digest,S:Current<'brand>>(self")
    begin=body.index("        requires self.valid()")
    end=body.index("        let ghost entry=self;",begin)
    spec=body[begin:end].replace("self.","self.ready().")
    spec=once(spec,"requires self.ready().valid(),model.valid(),native_float::native_model(),source.ready(),recorded(source.plan(),source.events()),",
        "requires self.ready().valid(),self.key().context==self.ready().assignment().context,model.valid(),native_float::native_model(),")
    spec=once(spec,"out matches Some(release) ==> {","out matches Some(observed) ==> {\n            let release=observed.answer();")
    spec=once(spec,"release.issued()==source.events()+release.seen() && recorded(source.plan(),release.issued())",
        "release.issued()==release.seen() && certified(self.key(),observed.returns(),release.seen())\n            &&& observed.returns().len()==release.seen().len()")
    body=body[:begin]+spec+body[end:]
    body=once(body,"source:S)->(out:Option<ScheduledAnswer>)","live:S)->(out:Option<ObservedAnswer>)")
    begin=body.index("        let ghost entry=self;")
    head=body[:begin]; tail=body[begin:].replace("self.","ready.")
    tail=once(tail,"let ghost entry=self;","let mut ready=self.ready;let source=Projected::new(self.grant,live);let ghost entry=ready;")
    tail=once(tail,"proof {events.describe();}","""proof {
            events.describe();events.issuer_law();events.issuer().certificate();
            let feed=events.issuer();let s=feed.observations();let b=feed.events();
            assert(feed.lane()==Some((feed.key().row,feed.key().context,feed.key().worker)));
            assert(events.lane()==source.lane());
            assert(feed.key()==source.key());
            if s.len()<b.len() {
                let i=s.len() as int;
                assert(b[i].is_none());
                if i+1<b.len() || events.state()==PollPhase::Active {assert(b[i]==Some(false));}
                else {assert(b[i]==b.last());}
            }
        }""")
    tail=once(tail,"Some(ScheduledAnswer{answer,seen:Ghost(events.seen()),issued:Ghost(events.issued()),state:Ghost(events.state())})",
        "let result=ScheduledAnswer{answer,seen:Ghost(events.seen()),issued:Ghost(events.issued()),state:Ghost(events.state())};\n        Some(ObservedAnswer{answer:result,stamps:Ghost(events.issuer().observations())})")
    root.write_text(x+(HERE/"poll_observations_wire.rs").read_text())
    scheduled.append(root,"impl<'brand> ObservedEpoch<'brand>{\n"+head+tail+"\n}")
    return root,prod,lib

def native_prefix(work,elf,clang,lld,qemu,client_run):
    from contextlib import ExitStack
    import select,socket,struct,subprocess,threading,queue
    sys.path.insert(0,str(NATIVE))
    from embedding_vectors import build_linked_runner
    receipt=json.loads((NATIVE/"cancellation_poll_evidence.json").read_bytes())
    fixed.check_hash(NATIVE/"cancellation_poll_evidence.json",NATIVE_RECEIPT)
    for n,h in receipt["source_sha256"].items():fixed.check_hash(ROOT/n,h)
    for n,p in (("clang",clang),("lld",lld),("qemu",qemu)):fixed.check_hash(p,receipt["tools_sha256"][n])
    expected=receipt["profiles"]["framed"]["elf_sha256"];fixed.check_hash(elf,expected)
    assembly=(NATIVE/"cancellation_poll.S").read_text()
    # A worker receives its public test call budget only in this harness.
    assembly=once(assembly,"    mov x21, #6","""    add x1, x20, #25
    mov x2, #1
    bl input
    ldrb w21, [x20, #25]""")
    guest=build_linked_runner(elf,work,clang,lld,json.loads((NATIVE/"generation-emission-layout.json").read_bytes()),assembly,expected)
    def run(cpu,mode,interactive):
        public=[]
        with ExitStack() as stack:
            def retain(cmd,**options):
                proc=subprocess.Popen(cmd,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE,bufsize=0,**options)
                def clean():
                    if proc.poll() is None:proc.kill();proc.wait()
                stack.callback(clean)
                return proc
            client=retain(client_run) if interactive else None
            workers=[]
            for count in [2,3]:
                peer,inside=socket.socketpair();stack.enter_context(peer);stack.enter_context(inside)
                proc=retain([qemu,"-cpu",cpu,"-strace",guest],pass_fds=(inside.fileno(),))
                counts=queue.Queue()
                def reader(stream=proc.stderr,q=counts):
                    for raw in stream:
                        match=re.search(rb"\bppoll\([^\n]*?\) = (-?\d+)",raw)
                        if match:q.put(int(match[1]))
                thread=threading.Thread(target=reader,daemon=True);thread.start()
                proc.stdin.write(bytes([mode=="direct",count]));proc.stdin.flush()
                workers.append((proc,peer,inside,counts,thread))
            groups=[((0,0),[(0,"idle")]),((0,1),[(1,"idle"),(0,"close_peer")]),
                    ((1,1),[(1,"readable")]),((1,2),[(1,"close_peer")])]
            offsets=[0,0]
            for (requested,number),actions in groups:
                if client:
                    if not select.select([client.stdout],[],[],90)[0]:raise ValueError("simulator did not request its next observation")
                    line=client.stdout.readline()
                    if line!=f"NEED {requested} {number}\n".encode():raise ValueError("unexpected demand: "+repr(line)+" "+client.stderr.read(2000).decode() if not line else repr(line))
                batch=[]
                for row,action in actions:
                    proc,peer,inside,counts,_=workers[row]
                    if action=="close_peer":peer.close()
                    elif action=="readable":os.write(peer.fileno(),b"x")
                    proc.stdin.write(struct.pack("<i",inside.fileno()));proc.stdin.flush()
                    if not select.select([proc.stdout],[],[],15)[0]:raise ValueError("late service callback")
                    bit=proc.stdout.read(1)
                    if bit not in (b"\0",b"\1"):raise ValueError("invalid service callback result")
                    n=counts.get(timeout=15)
                    if n not in (0,1):raise ValueError("unexpected Linux result class")
                    batch.append([row,offsets[row],n,bit[0]]);offsets[row]+=1
                public.extend(batch)
                if client:
                    message=str(len(batch))+"\n"+"".join(" ".join(map(str,r))+"\n" for r in batch)
                    client.stdin.write(message.encode());client.stdin.flush()
            for proc,_,_,q,thread in workers:
                proc.stdin.close();proc.wait(timeout=15);thread.join(timeout=5)
                if proc.returncode or proc.stdout.read() or not q.empty() or thread.is_alive():raise ValueError("unexpected extra native event")
            if client:
                output,err=client.communicate(timeout=90)
                if client.returncode or output!=b"DONE distinct model records and receipts\n":
                    raise ValueError("simulator failed: "+repr(output)+" "+err.decode()[-3000:])
            expect=[[0,0,0,0],[1,0,0,0],[0,1,1,1],[1,1,0,0],[1,2,1,1]]
            if public!=expect:raise ValueError("different native public trace: "+str(public))
            return public
    profiles={f"{cpu}/{mode}":run(cpu,mode,cpu=="max" and mode=="checked" and bool(client_run))
        for cpu in ("max","cortex-a53") for mode in ("checked","direct")}
    return profiles,expected

def erased(work,verus,rustc,root,prod,lib):
    native=work/"native";native.mkdir()
    common=[rustc,"--edition=2021","-C","opt-level=2","-L",f"dependency={verus.parent}","-L",f"dependency={native}","--extern",f"vstd={verus.parent}/libvstd.rlib"]
    def ext(n):return ["--extern",f"{n}={native}/lib{n}.rlib"]
    boundary="confined_boundary";inference="confined_inference";producer="confined_producer"
    for n,src,flags in ((boundary,ROOT/"tee/boundary/src/lib.rs",[]),(inference,lib,["--cfg",'feature="decoder"',"--cfg",'feature="tokenizer"']),
                        (producer,prod,[*ext(boundary),*ext(inference)]),("public_external",root,[*ext(boundary),*ext(inference),*ext(producer)])):
        fixed.capture([*common,"--crate-name",n,"--crate-type","rlib","--out-dir",native,*flags,src],work)
    base=(HERE/"public_external_vectors.rs").read_text().split("fn context_limit_prompt()",1)[0]
    base=once(base,"assert_eq!(c.context,0)","assert!(c.context<2)")
    vectors=native/"vectors.rs";vectors.write_text(base+(HERE/"poll_observations_vectors.rs").read_text())
    binary=native/"observed"
    fixed.capture([*common,*ext(boundary),*ext(inference),*ext("public_external"),vectors,"-o",binary],work)
    bad=native/"forge.rs";bad.write_text("use public_external::poll_observations::{Token,Stamp};\nfn forge<'a>(stamp:Stamp)->Token<'a>{Token{stamp,brand:std::marker::PhantomData}}\n")
    status,log=fixed.capture([*common,"--crate-type","lib",*ext("public_external"),bad,"--out-dir",native],work,ok=False)
    if not status or "error[E0451]" not in log:raise ValueError("expected private token constructor rejection: "+log)
    bad=native/"mix.rs"
    bad.write_text("use public_external::poll_observations::{Book,with_observations};\nfn join<'a>(_:&mut Book<'a>,_:&mut Book<'a>){}\npub fn mix(){with_observations(|first|with_observations(|second|join(&mut first.book(),&mut second.book())))}\n")
    status,log=fixed.capture([*common,"--crate-type","lib",*ext("public_external"),bad,"--out-dir",native],work,ok=False)
    if not status or "error[E0521]" not in log:raise ValueError("expected distinct observation brands: "+log)
    return binary

def controls(work,root,a):
    src=root.with_name("poll_observations.rs")
    out={}
    def reject(name,module,method,file,old,new):
        flags=["--verify-root"] if module is None else ["--verify-only-module",module]
        out[name]=scheduled.rejection(work,root,file,[*a["packet"],*flags,"--verify-function","*"+method],old,new)
    reject("ignore_worker","poll_observations","same",src," && self.worker==b.worker","")
    reject("mint_without_syscall_entry","poll_observations","observe",src,"matches!(r.stage,State::Inside) && v.check()","v.check()")
    reject("accept_inconsistent_kernel_error","poll_observations","check",src,"!matches!(self.result,ResultClass::Error) || self.cancellation","true")
    reject("drop_source_row","poll_observations","next_authorized",src,"t.stamp.route.same(&self.grant.route) && ","")
    reject("accept_wrong_ordinal","poll_observations","next_authorized",src," && t.stamp.ordinal==self.index","")
    reject("infer_cancellation_from_ready_count","poll_observations","next_authorized",src,"let b=t.stamp.result.cancellation;","let b=!matches!(t.stamp.result.result,ResultClass::Zero);")
    reject("turn_missing_into_cancellation","poll_observations","next_authorized",src,"self.outputs@.push(None));}None","self.outputs@.push(None));}Some(true)")
    reject("take_foreign_queued_token","poll_observations","claim",src,"let t=self.pending.remove(i);","let t=self.pending.remove(0);")
    reject("bind_wrong_external_context",None,"register_poll_worker",root,"book.register(self.assignment.context,worker)","book.register(0,worker)")
    return out


def check(work,args):
    game=fixed.pinned_inputs();root,prod,lib=stage(work)
    verus=args.verus.resolve();ex=work/"exports";ex.mkdir();a=fixed.arguments(verus,ex)
    counts={}
    for n,src in (("std",ROOT/"proof/stdlib/src/lib.rs"),("boundary",ROOT/"tee/boundary/src/lib.rs"),("inference",lib),("producer",prod)):
        flags=[] if n=="std" else ["--no-cheating"]
        counts[n]=fixed.strict([*a[n],*flags,"--compile","--export",ex/(n+".vir"),"--out-dir",ex,src],work)
    counts["packet"]=fixed.strict([*a["packet"],"--no-cheating",root],work)
    if counts!={"std":0,"boundary":682,"inference":445,"producer":25,"packet":222}:raise ValueError("different strict proof sizes")
    rejected=controls(work,root,a)
    vector=erased(work,verus,args.rustc,root,prod,lib)
    guest=work/"guest";guest.mkdir()
    traces,image=native_prefix(guest,args.service.resolve(),args.clang.resolve(),args.lld.resolve(),args.qemu.resolve(),
        [vector,args.weights.resolve(),fixed.EXPECTED_MODEL])
    sources=[HERE/n for n in ("check_poll_observations.py","poll_observations.rs","poll_observations_wire.rs","poll_observations_vectors.rs","scheduled_external_evidence.json")]
    sources.append(NATIVE/"cancellation_poll_evidence.json")
    return {"verified":counts,"semantic_controls":rejected,"selected_service_sha256":image,"generated_game_sha256":game,
        "native_trace_fields":["row","ordinal","ppoll_result_class","cancellation"],"emulated_linux_prefixes":traces,
        "runtime":{"interactive":"two live workers, two contexts of one scheduler, separated closures, two distinct model records and receipts",
        "prefix_cases":["in-flight syscall","foreign token","out-of-order token","successful readiness and continued computation","invalid error then worker stop"],
        "private_constructor":"Rust E0451 on forged token","registry_isolation":"Rust E0521 on cross-registry brand"},"public_checkpoint_sha256":fixed.EXPECTED_MODEL,
        "inputs_sha256":{str(s.relative_to(ROOT)):fixed.sha(s) for s in sources},
        "staged_sha256":{str(s.relative_to(work)):fixed.sha(s) for s in [root,root.with_name("poll_observations.rs"),lib.with_name("scheduled_external_polls.rs")]},
        "verus_sha256":{n:fixed.sha(verus.parent/n) for n in ("verus","rust_verify","vstd.vir","z3")}}

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    for key in ("weights","service","clang","lld","qemu"):ap.add_argument("--"+key,required=True,type=Path)
    ap.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS"));ap.add_argument("--rustc",default="rustc")
    args=ap.parse_args()
    if not args.verus:ap.error("source scripts/env.sh or provide --verus")
    with tempfile.TemporaryDirectory() as tmp: print(json.dumps(check(Path(tmp),args),indent=2,sort_keys=True))
