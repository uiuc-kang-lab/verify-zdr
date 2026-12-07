"""Compile the ordinary ownership-bearing Rust bodies around public returning effects."""
import hashlib
import os
from pathlib import Path
import subprocess
import tarfile
import tomllib

HERE=Path(__file__).resolve().parent

def check(ok,why):
    if not ok:raise ValueError(why)

def once(s,old,new):
    check(s.count(old)==1,"wrong production source replacement: "+old)
    return s.replace(old,new)

def span(s,start,end):
    return s[s.index(start):s.index(end,s.index(start))]

def inputs(root):
    protocol=(root/"tee/nitro/src/protocol.rs").read_text()
    cli=(root/"tee/nitro/src/bin/client.rs").read_text()
    chan=(root/"tee/src/channel.rs").read_text()
    # Capture original ownership-bearing statements and map external effects only.
    req=span(protocol,"pub fn request(\n","// Fixed-format body:")
    req=once(req,"let mut record=SecretBuffer::new(","let mut record=SecretBuffer::new_for(2,")
    req=once(req,"let mut plaintext=SecretBuffer::new(","let mut plaintext=SecretBuffer::new_for(3,")
    req=once(req,"let mut exact=SecretBuffer::new(","let mut exact=SecretBuffer::new_for(4,")
    encode=span(protocol,"pub fn encode_request(","pub fn decode_request(")
    encode=once(encode,"Zeroizing::new(Vec::with_capacity(","Zeroizing::new_for(1,8 + text.len(), Vec::with_capacity(")
    prompt=span(cli,"fn read_prompt(","struct ClientOutput")
    prompt=once(prompt,"Zeroizing::new(vec![", "Zeroizing::new_for(0,MAX_INPUT + 1,vec![")
    resp=span(chan,"#[derive(Clone, Copy, Debug, PartialEq, Eq)]\npub enum ResponseStatus","impl ClientSession {")
    resp=once(resp,"Ok(Self {storage,status})","emit(storage.0.id,Event::MoveToResponse); Ok(Self {storage,status})")
    post=span(cli,"    let input = read_prompt(","\n}\n")
    post=once(post,"unbuffered(&std::io::stdin())?","reader")
    post=once(post,"unbuffered(&std::io::stdout())","Ok(io::sink())")
    return {"PRODUCTION_MEMORY":(root/"tee/src/memory.rs").as_posix(),"RESPONSE_TYPE":resp,"REQUEST_FUNCTION":req,
            "ENCODE_FUNCTION":encode,"READ_PROMPT":prompt,"CLI_SUFFIX":post}

def dependency(root,archive,work):
    lock=tomllib.loads((root/"tee/Cargo.lock").read_text())
    [entry]=[p for p in lock["package"] if p["name"]=="zeroize"]
    key=entry["checksum"]
    check(entry["version"]=="1.8.2" and hashlib.sha256(archive.read_bytes()).hexdigest()==key,
          "wrong complete zeroize crate or lockfile")
    src=work/"zeroize.rs"
    with tarfile.open(archive) as t:
        for name,dest in (("lib",src),("x86",work/"x86.rs"),("aarch64",work/"aarch64.rs")):
            dest.write_bytes(t.extractfile(f"zeroize-1.8.2/src/{name}.rs").read())
    dep=src.read_text()
    vec=span(dep,"impl<Z> Zeroize for Vec<Z>","impl<Z> ZeroizeOnDrop for Vec<Z>")
    check(vec.index("self.iter_mut().zeroize()") < vec.index("self.clear()") < vec.index("self.spare_capacity_mut().zeroize()"),
          "other Vec source order")
    may=span(dep,"impl<Z> Zeroize for [MaybeUninit<Z>]","///")
    check("volatile_set(ptr, MaybeUninit::zeroed(), size)" in may and "atomic_fence();" in may,
          "different full-capacity source clear")
    check("self.0.zeroize()" in span(dep,"impl<Z> Drop for Zeroizing<Z>","#[cfg(feature = \"serde\")]"),
          "other wiping owner")
    return src,key

def expected(kind,n,m):
    def alloc(id,len_):return [f"a{id}:{len_}"]
    def drop(id):return [f"b{id}",f"f{id}"]
    body=n+8
    prefix=alloc(0,16385)
    if kind in ("ReadError","LargeInput","Utf8Error","TokenError"):return prefix+drop(0)
    prefix+=alloc(1,body)+drop(0)
    if kind=="Oversize":return prefix+drop(1)
    prefix+=alloc(2,body+9)+alloc(3,m+10)
    if kind=="EffectError":return prefix+drop(3)+drop(2)+drop(1)
    stored={"InvalidCode":10,"ShortRecord":9,"LongErrorRecord":11,"Rejected":10,"Cancelled":10,"Failed":10}.get(kind,m+10)
    prefix+=alloc(4,stored)
    if kind in ("InvalidCode","ShortRecord","LongErrorRecord"):return prefix+drop(4)+drop(3)+drop(2)+drop(1)
    return prefix+["m4"]+drop(3)+drop(2)+drop(1)+["o4"]+drop(4)

def replay(root,archive,rustc,verus,work):
    dep,checksum=dependency(root,archive,work)
    env=os.environ|{"RUSTFLAGS":""}
    def run(args):
        return subprocess.run(args,cwd=work,env=env,text=True,capture_output=True)
    z=work/"libzeroize.rlib"
    proc=run([rustc,"--edition=2021","--cfg",'feature="alloc"',"--crate-type","lib","--crate-name","zeroize",dep,"-o",z])
    check(proc.returncode==0,proc.stderr)
    lib=work/"libowner_life.rlib"
    source=HERE/"owners.rs"
    common=[verus,"--crate-type","lib","--crate-name","owner_life","--no-cheating","--num-threads","1","--triggers-mode","silent"]
    p=run([*common,"--compile","-o",lib,source])
    check(p.returncode==0 and "verification results:: 14 verified, 0 errors" in p.stdout+p.stderr,p.stdout+p.stderr)
    production=(root/"tee/boundary/src/records.rs").read_text()
    marker="pub open spec fn response_valid("
    original=production[production.index(marker):production.index("\n}",production.index(marker))+2]
    check(original in source.read_text(),"different production response_valid predicate")
    text=(HERE/"fixture.rs.in").read_text()
    for key,s in inputs(root).items():text=once(text,key,s)
    template=work/"fixture.rs"
    template.write_text(text)
    compile_args=[rustc,"--edition=2021","-A","warnings","--extern",f"zeroize={z}","--extern",f"owner_life={lib}",
                  "-L","dependency="+str(verus.parent),template]
    exe=work/"fixture"
    proc=run([*compile_args,"-o",exe])
    check(proc.returncode==0,proc.stderr)
    out=run([exe]);check(out.returncode==0,out.stderr)
    observed={}
    prefix_count=0
    wiping_cuts=0
    moved_cuts=0
    for line in out.stdout.splitlines():
        kind,n,m,trace=line.split();n=int(n);m=int(m)
        words=trace.split(",")
        check(words==expected(kind,n,m),"ordinary Rust drop trace differs: "+line)
        states={};finished=set();pending=set();moved=set();peak=0
        for mark in words:
            op,entry=mark[0],mark[1:];id=int(entry.split(":")[0])
            if op=="a":states[id]=int(entry.split(":")[1])
            if op=="b":
                check(id in states and id not in pending,"drop begins without a due owner")
                pending.add(id)
                moved.discard(id)
            if op=="m":
                check(id in states and id not in pending and id not in moved,"repeated response move")
                moved.add(id)
            if op=="o":
                check(id in moved,"caller borrow lacks its live response owner")
            if op=="f":
                check(id in pending,"credit precedes destructor return")
                pending.remove(id)
                check(id in states and id not in finished,"double credit")
                del states[id];finished.add(id)
            wiping_cuts+=bool(pending)
            moved_cuts+=bool(moved)
            peak=max(peak,sum(states.values()))
        check(not states,"unsettled normal-return obligations")
        if kind in ("OutputError","Success"):
            check(peak==max(16385+n+8,2*(n+8)+2*m+29),"wrong reached success peak")
        observed[f"{kind}/{n}/{m}"]={"events":words,"peak_declared_owner_bytes":peak}
        prefix_count+=len(words)+1
    check(len(observed)==16 and observed["Success/16384/61440"]["peak_declared_owner_bytes"]==155693,
          "wrong case menu")
    controls={}
    for flag,code in (("negative_use_after_move","E0382"),("negative_escape_borrow","E0515")):
        proc=run([*compile_args,"--cfg",flag,"-o",work/"denied"])
        check(proc.returncode!=0 and code in proc.stderr,"invalid affine program was not rejected as intended")
        controls[flag]=code
    src=source.read_text()
    subs={"credit_a_pending_destructor":("Some(Owner::Wiping(n)),\n        (Owner::Wiping(n),Event::FinishDrop)",
                "Some(Owner::Released(n)),\n        (Owner::Wiping(n),Event::FinishDrop)"),
          "clear_one_past_the_prefix":("now.update(k as int,Some(0u8))","now.update(k as int + 1,Some(0u8))"),
          "forgive_the_returned_owner":("history(exact,returned)==Some(Owner::Response(n))","history(exact,returned)==Some(Owner::Released(n))"),
          "omit_a_live_record_byte":("2*l+2*m+29<=155693","2*l+2*m+29<=155692")}
    for name,(old,new) in subs.items():
        check(old in src,"wrong abstract fault site")
        # Change only the formal semantics for the first control; the executable stays original.
        if name=="credit_a_pending_destructor":mut=src.replace(old,new,1)
        else:mut=once(src,old,new)
        bad=work/"altered.rs";bad.write_text(mut)
        proc=run([*common,bad])
        check(proc.returncode!=0 and ("postcondition not satisfied" in proc.stderr+proc.stdout or
              "precondition not satisfied" in proc.stderr+proc.stdout),"wrong negative outcome for "+name)
    return dict(zeroize_crate_sha256=checksum,synthetic_owner_traces=observed,stopped_prefixes=prefix_count,
                pending_destructor_cuts=wiping_cuts,moved_result_cuts=moved_cuts,
                strict_obligations=14,strict_controls=list(subs),rust_ownership_controls=controls)
