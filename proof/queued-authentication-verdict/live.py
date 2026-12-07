"""Run three original stateful Snow workers with identical common public input and delayed suffixes."""
from contextlib import ExitStack
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

from stage_verdict import HERE, NATIVE, QUEUE, SNOW, digest, load, must

CASES=("complete","corrupt","close")

def command(args,cwd):
    proc=subprocess.run(args,cwd=cwd,text=True,capture_output=True,timeout=400)
    must(not proc.returncode,proc.stdout+proc.stderr)
    return proc.stdout

def template(root,docs,sandbox):
    model=load(root/"proof/two-client-access-observation/check.py","native_test_inputs")
    vector=load(root/model.VECTORS,"native_key_schedule")
    held=load(root/"proof/paused-native-client/check.py","native_record")
    archive=json.loads((root/model.ARCHIVE).read_bytes())
    ordinary=json.loads((root/"proof/two-client-access-observation/evidence.json").read_bytes())
    packet=docs[SNOW]
    native=docs[NATIVE]["profiles"]
    common=native["max"]["cut"]["watched_word"]
    must(common==native["cortex-a53"]["cut"]["watched_word"],"different CPU public prefixes")
    arrays=[]
    golden=[]
    for slot in range(2):
        _,frames=model.synthetic_session(slot,"max",archive,vector,held)
        hashes=[sha256(f).hexdigest() for f in frames]
        for cpu in native:
            must(hashes==ordinary["profiles"][cpu]["clients"][slot]["public_frame_sha256"],"different enrolled frames")
        arrays.append("["+",".join("&["+ ",".join(map(str,f))+"]" for f in frames)+"]")
        golden.append(frames)
    plain=held.PLAIN
    from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
    from cryptography.exceptions import InvalidTag
    for case in CASES:
        calls=packet["continuations"][case]["client_receive_calls"]
        if not calls:
            must(case=="close","lost actual receive")
            continue
        _,wire,returned,_=calls[0]
        ref=golden[0][3][4:]
        operand=bytes.fromhex(wire)
        must(len(operand)==len(ref) and operand[:-16]==ref[:-16],"changed encrypted body")
        _,_,_,key,_,_=vector.public_fixture("honest",0)
        aead=ChaCha20Poly1305(key)
        try:
            restored=aead.decrypt(bytes(12),operand,b"")
            must(restored==plain,"different tested open")
            authentic=True
        except InvalidTag:
            authentic=False
        must(authentic==(returned=="receipt") and authentic==(case=="complete"),"numerical/Snow mismatch")
    text="const FRAMES:[[&[u8];5];2]=["+ ",".join(arrays)+"];\n"
    text+="const COMMON:&[(u64,u64)]=&["+ ",".join(f"({a},{b})" for a,b in common)+"];\n"
    text+="const REQUEST:&[u8]=&"+str(list(b"\x01"+bytes(8)+b"A"))+";\n"
    text+="const PLAIN:&[u8]=&"+str(list(plain))+";\n"
    (sandbox/"inputs.rs").write_text(text)
    v=(root/"proof/queued-native-access/vectors.rs").read_text()
    setup=v[v.index("fn setup("):v.index("// The earlier send")]
    a=setup.index("fn initial(")
    b=setup.index("    enable(&mut q,Input::Start,0);",a)
    setup=setup[:a]+"""fn initial()->(W,Calls) {
    let (inner,observations)=SnowGame::new(true);
    let calls=Rc::new(RefCell::new(Vec::new()));
    let mut q=Q::new(Game{inner,calls:calls.clone(),observations},2,2,[2;7],None);
"""+setup[b:]
    must(setup.count("(Worker::new(q),calls)")==1,"changed handshake setup")
    (sandbox/"setup.rs").write_text(setup)
    r=(root/"proof/blocked-client-packet-replay/replay.rs").read_text()
    seeds=r[r.index("fn native_seed("):r.index("\nstruct Sha;")]
    (sandbox/"seeds.rs").write_text(seeds.replace("    digest(format!","    snow_traffic::digest(format!"))
    return golden

def binary(root,docs,work,entry,verus,prepared=False):
    sandbox=work/"snow"
    sys.path.insert(0,str(root/"proof/noise-packets"))
    import check_native_relay as relay
    if not prepared:
        _,meta=relay.build(sandbox,verus,"rustc","cargo")
        must(meta["staged_snow_game_sha256"]==docs[SNOW]["build"]["snow_game_sha256"],"different stock Snow stage")
    must(digest(sandbox/"snow_traffic.rs")==docs[SNOW]["build"]["snow_game_sha256"],"different stateful game")
    rust=command(["rustc","-vV"],work).strip()
    must(rust==docs[SNOW]["build"]["rustc"],"different Rust compiler")
    template(root,docs,sandbox)
    (sandbox/"native_relay_vectors.rs").write_bytes((HERE/"driver.rs").read_bytes())
    lookup=["-L",f"dependency={verus.parent}","-L",f"dependency={sandbox}"]
    libs=[f for name in ("application_scheduler","length_dummy","confined_boundary")
          for f in ("--extern",f"{name}={sandbox}/lib{name}.rlib")]
    command(["rustc","--edition=2021","--crate-name","application_scheduler","--crate-type","rlib",*lookup,
             "--extern",f"vstd={verus.parent}/libvstd.rlib","--out-dir",sandbox,entry],sandbox)
    command(["cargo","rustc","--jobs","1","--bin","native-relay","--locked","--offline","--release",
             "--target-dir",sandbox/"target","--",*lookup,*libs],sandbox)
    return sandbox/"target/release/native-relay"

def emit(proc,line):
    proc.stdin.write(line+"\n")
    proc.stdin.flush()

def token(proc,op,event):
    emit(proc,f"{op} {event[0]} {event[1]}")

def observe(proc):
    line=proc.stdout.readline()
    if not line:
        raise ValueError("worker exited before checkpoint: "+proc.stderr.read())
    return line.strip()

def run_live(exe,docs):
    packet=docs[SNOW]
    profiles=docs[NATIVE]["profiles"]
    reference=profiles["max"]
    for cpu in profiles:
        must(profiles[cpu]["cut"]["watched_word"]==reference["cut"]["watched_word"],cpu)
        for case in CASES:
            a=profiles[cpu]["continuations"][case]
            b=reference["continuations"][case]
            must(a["watched_suffix"]==b["watched_suffix"] and a["peer_continuation"]==b["peer_continuation"],cpu)
    archive=reference["continuations"]
    with ExitStack() as stack:
        workers={}
        for case in CASES:
            p=stack.enter_context(subprocess.Popen([exe],stdin=subprocess.PIPE,stdout=subprocess.PIPE,
                                      stderr=subprocess.PIPE,text=True))
            stack.callback(p.kill)
            workers[case]=p
        cut={case:observe(p) for case,p in workers.items()}
        must(set(cut.values())=={"CUT 36 0 1 - A 1 2"},"changed public cut "+str(cut))
        # No continuation is written until all three live initial reports agree.
        for case,p in workers.items():
            control=archive[case]["peer_continuation"]
            emit(p,control[1] if len(control)>1 else "EOF")
            suffix=archive[case]["watched_suffix"]
            for event in (suffix[:-1] if case!="close" else suffix):
                token(p,"M",event)
            emit(p,"MID")
        mid={case:observe(p) for case,p in workers.items()}
        must(mid["complete"]==mid["corrupt"]=="MID 42 1 1 - A 2 2",str(mid))
        must(mid["close"]=="MID 37 0 1 - A 1 2",str(mid))
        # The body-complete processes have both returned from Snow and delivered adapter
        # cleanup/release marks; neither has received its native accept/reject instruction.
        reports={}
        for case,p in workers.items():
            if case!="close":
                # The incompatible *observed branch* is a finite post-return monitor control.
                other="complete" if case=="corrupt" else "corrupt"
                token(p,"HOLD",archive[other]["watched_suffix"][-1])
                token(p,"M",archive[case]["watched_suffix"][-1])
            emit(p,"END")
            out,err=p.communicate(timeout=20)
            must(not err and p.returncode==0,str((case,err)))
            lines=out.splitlines()
            expected={"complete":"END 43 1 1 A A 2 2","corrupt":"END 43 1 1 R A 2 2","close":"END 37 0 1 - A 1 2"}[case]
            must(lines[0]==expected,case+" "+out)
            expected_phases,native_phase,current=["00"],[0,0],None
            marks=reference["emissions_through_cut"]
            late={"complete":[0,6,7,8,9,10,11],"corrupt":[0,6,7,8,9,10,12],"close":[0]}[case]
            word=reference["cut"]["watched_word"]+archive[case]["watched_suffix"]
            for (tag,value),mark in zip(word,marks+late,strict=True):
                if tag==0: current=value
                if mark==7: native_phase[current]=1
                if mark==8: native_phase[current]=2
                if mark in (11,12): native_phase[current]=0
                expected_phases.append("".join(map(str,native_phase)))
            must(lines[1]=="PHASES "+",".join(expected_phases),"per-owner phase mismatch at a native prefix")
            rows=[line.split() for line in lines[2:]]
            must(len(rows)==(1 if case=="close" else 2) and rows[0][0:2]==["OPEN","1"] and rows[0][3]=="receipt",case)
            must(rows[0][2]==packet["common_cut"]["transfers"][-2][2][8:] and
                 rows[0][4]==packet["common_cut"]["peer_receipt_frame"][8:],"other slot changed")
            own=[[ "InitiatorReceive",wire,kind,value] for _,slot,wire,kind,value in rows if slot=="0"]
            must(own==packet["continuations"][case]["client_receive_calls"],"actual replay operand/class differs")
            reports[case]={"before_verdict":mid[case],"complete":lines[0],"own_actual_open":own,
                           "other_actual_open":rows[0][1:],"prefixes_checked":len(expected_phases),
                           "per_owner_phase_sha256":sha256(lines[1].encode()).hexdigest(),
                           "late_stages":expected_phases[36:]}
    return {"common_committed_before_any_continuation":cut["complete"],"all_intermediate_reports_before_final_verdict":True,
            "profiles":sorted(profiles),"continuations":reports}
