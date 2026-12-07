#!/usr/bin/env python3
"""Verify the public instruction monitor and replay its concrete ARM64 inputs."""
import argparse
from collections import deque
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "proof/client-provider-prefixes"))
import control
from control import PHASES, require, sites
import native

GRAPH = "proof/client-provider-prefixes/evidence.json"
NATIVE = "proof/native-client-record-sites/evidence.json"
PINS = {GRAPH: "892b2d03771fa1ca2de8f939ba94ce5bad249e50a331265641a5d07e68812f4e", NATIVE: "4d1a75f82a5382a0e58687e545e4d79b5d31b206e8a3d1011f3132d5608de387"}
MASK64 = 2**64-1


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def encode(items):
    return " ".join(map(str, items))


def execute(args, **kwargs):
    return subprocess.run(args, text=True, capture_output=True, timeout=360, **kwargs)


def compile_checker(work, verus):
    shutil.copyfile(ROOT/"proof/client-provider-prefixes/prefix.rs", work/"graph.rs")
    shutil.copyfile(HERE/"driver.rs", work/"main.rs")
    shutil.copyfile(HERE/"monitor.rs", work/"monitor.rs")
    flags = [verus, "--num-threads", "1", "--triggers-mode", "silent", "--no-cheating"]
    exe = work/"public-monitor"
    result = execute([*flags, "--compile", "-o", exe, work/"main.rs"], cwd=work)
    log = result.stdout+result.stderr
    m = re.search(r"^verification results:: (\d+) verified, 0 errors$", log, re.M)
    require(result.returncode == 0 and m and "partial verification" not in log, log)
    return exe, flags, int(m[1])


def checked_input(exe, payload, rejection=None):
    p = execute([exe],input=payload)
    if rejection is None:
        require(p.returncode == 0, p.stderr)
    else:
        require(p.returncode == 1 and p.stderr.strip()==rejection,"unexpected control status")
    return p.stdout.splitlines()


def serialize(start, masks, pcs, edges):
    nodes = [x for pc,row in zip(pcs,masks,strict=True) for x in (pc,sum(1<<j for j,b in enumerate(row) if b))]
    return encode(["certify", start, len(pcs), *nodes, len(edges), *(i for edge in edges for i in edge)])


def native_graph(client, parent):
    inputs = [json.loads((ROOT/"proof/model-decoder"/(n+"_evidence.json")).read_bytes())
              for n in ("client_request_seal","client_response_open")]
    edges, _, _ = control.native_edges(client.read_bytes(),*inputs)
    start,masks,indexed,digest,reach = control.certificate(edges)
    require(digest==parent["cfg_sha256"],"different native transition system")
    ordered = sorted(reach, key=lambda x:(isinstance(x,str),x))
    pcs = [node if isinstance(node,int) else 0 for node in ordered]
    require(all(0<node<2**64 for node in ordered if isinstance(node,int)), "ambiguous summary encoding")
    targets = {dest:mark for _,dest,mark in edges if mark}
    require(len(targets)==12, "different public milestone locations")
    return edges,start,masks,pcs,indexed,targets


def monitor(exe, slots, observations, rejection=None):
    flat = [v for obs in observations for v in obs]
    return list(map(int, checked_input(exe, encode(["observe",slots,len(observations),*flat]),rejection)))


def single(exe, pc_list):
    return monitor(exe,1,[(0,0),*((1,pc) for pc in pc_list)])[1:]


def active_marks(marks):
    return [m for m in marks if m]


def replay(exe,runs):
    summaries={}
    interleavings=0
    for cpu, trials in runs.items():
        summaries[cpu]={}
        by_case={}
        for name, pcs in trials.items():
            marks=single(exe,pcs)
            by_case[name]=marks
            expected = ([] if name=="small_destination" else list(range(1,6)) if name in (
                "request_write_stop","partial_header","partial_body","short_complete")
                else [*range(1,11),12 if name=="rejected_open" else 11])
            require(active_marks(marks)==expected,"wrong native count on "+name)
            n=pcs.index(sites.REQUEST)
            require(n>0 and not any(marks[:n+1]),"handshake calls charged before request entry")
            summaries[cpu][name]={"instruction_locations":[hex(pc) for pc in pcs],
                                  "pre_request_observations":n,"marks":expected}
        # These are deterministic shuffles of separately recorded native streams.
        # Switch at every watched instruction and compare every prefix's emission.
        for left in trials:
            for right in trials:
                inputs=[]
                want=[]
                streams=(trials[left],trials[right])
                expected=(by_case[left],by_case[right])
                for j in range(max(map(len,streams))):
                    for slot in (1,0) if j%2 else (0,1):
                        if j<len(streams[slot]):
                            inputs.extend(((0,slot),(1,streams[slot][j])))
                            want.extend((0,expected[slot][j]))
                require(monitor(exe,2,inputs)==want,"wrong interleaved observer")
                interleavings+=1
    return summaries,interleavings


def delay_witness(exe,edges,targets):
    # Find a genuine graph path ending immediately before the first adapter
    # entry. Reveal only the instruction coordinates used by the monitor.
    queue=deque([sites.REQUEST]); prev={sites.REQUEST:None}
    outgoing={}
    for a,b,m in edges:
        outgoing.setdefault(a,[]).append((b,m))
    while queue:
        pc=queue.popleft()
        if pc==sites.SEAL_CALL: break
        for dest,mark in outgoing.get(pc,[]):
            if not mark and dest not in prev:
                prev[dest]=pc
                queue.append(dest)
    require(sites.SEAL_CALL in prev and (sites.SEAL,1) in outgoing[sites.SEAL_CALL],"no issue witness")
    path=[]; pc=sites.SEAL_CALL
    while pc is not None:
        path.append(pc)
        pc=prev[pc]
    public=[pc for pc in reversed(path) if pc==sites.REQUEST or pc in targets]
    before=active_marks(single(exe,public))
    after=active_marks(single(exe,[*public,sites.SEAL]))
    require(before==[] and after==[1],"wrong delayed-entry witness")
    return {"shared_delivered_locations":[hex(pc) for pc in public],"source_pc":hex(sites.SEAL_CALL),
            "undelivered_next_pc":hex(sites.SEAL),"possible_seal_issues":[0,1]}


def controls(exe,flags,work,start,masks,pcs,indexed):
    cases={}
    for why,from_pc,to_pc in (("hide the Snow decrypt entry",control.DECRYPT,0),
                              ("charge Snow issue at wrapper entry",sites.SEAL,control.ENCRYPT)):
        changed=list(pcs)
        changed[changed.index(from_pc)]=to_pc
        checked_input(exe,serialize(start,masks,changed,indexed),"certificate rejected")
        cases[why]="certificate rejected"
    # Recompile a plausible but wrong location classifier. The distinct paths
    # into the same error block have different marks even though the PC matches.
    original=(work/"monitor.rs").read_text()
    needle="0x385858 => if phase == 10 {12} else {0}"
    require(original.count(needle)==2,"changed shared error classifier")
    (work/"monitor.rs").write_text(original.replace(needle,"0x385858 => 12"))
    bad=work/"wrong-monitor"
    pr=execute([*flags,"--compile","-o",bad,work/"main.rs"],cwd=work)
    require(pr.returncode==0 and "0 errors" in pr.stdout+pr.stderr,pr.stdout+pr.stderr)
    checked_input(bad,serialize(start,masks,pcs,indexed),"certificate rejected")
    cases["always treat the shared error PC as a rejected open"]="certificate rejected"
    (work/"monitor.rs").write_text(original)
    # Losing a schedule switch can send the next operation to the wrong slot.
    seq=[(0,0),(1,sites.REQUEST),(1,sites.SEAL),(0,1),(1,sites.REQUEST),(1,sites.SEAL)]
    require(active_marks(monitor(exe,2,seq))==[1,1],"missing two independent seal entries")
    monitor(exe,2,seq[:3]+seq[4:],"inconsistent public prefix")
    cases["drop the switch before a second request entry"]="inconsistent public prefix"
    return cases


def evidence(args,work):
    for name,digest in PINS.items():
        require(sha(ROOT/name)==digest,"changed proof parent "+name)
    parent,prior=(json.loads((ROOT/name).read_bytes()) for name in (GRAPH,NATIVE))
    for record in (parent,prior):
        for group in ("inputs_sha256","runtime_imports_sha256","parents_sha256"):
            for file,pin in record.get(group,{}).items():
                require(sha(ROOT/file)==pin,"wrong proof or observer source "+file)
    for name,expected in parent["tools_sha256"].items():
        require(sha(args.verus.parent/name)==expected,"wrong verifier "+name)
    for name,expected in prior["tools_sha256"].items():
        require(sha(getattr(args,name))==expected,"wrong native tool "+name)
    edges,start,masks,pcs,indexed,targets=native_graph(args.client,parent)
    exe,flags,count=compile_checker(work,args.verus)
    packet=serialize(start,masks,pcs,indexed)
    require(checked_input(exe,packet)==["certificate accepted"],"invalid native PC-decoder certificate")
    native_dir=work/"native"
    native_dir.mkdir()
    runs=native.record(args.client,native_dir,args.clang,args.lld,args.qemu,ROOT,prior,set(targets)|{sites.REQUEST})
    summaries,shuffles=replay(exe,runs)
    shared="0x385858"
    shared_incoming=sorted({m for _,b,m in edges if b==int(shared,16)})
    require(shared_incoming==[0,12],"shared address no longer ambiguous")
    boundary=delay_witness(exe,edges,targets)
    negatives=controls(exe,flags,work,start,masks,pcs,indexed)
    local=list(HERE.glob("*.rs"))+list(HERE.glob("*.py"))+list(HERE.glob("*.md"))
    return {"schema":1,"client_sha256":parent["selected_client_sha256"],"cfg_sha256":parent["cfg_sha256"],
            "certificate_sha256":hashlib.sha256(packet.encode()).hexdigest(),
            "strict_verus":count,"tools_sha256":parent["tools_sha256"],"native_tools_sha256":prior["tools_sha256"],
            "watched_instruction_locations":1+len(targets),"shared_error_pc":shared,
            "incoming_marks_at_shared_error":shared_incoming,"executions":summaries,
            "interleaved_native_stream_pairs":shuffles,"one_delayed_observation":boundary,"semantic_controls":negatives,
            "scope":{"theorem":"observed_balance","public_inputs":["Schedule(slot)","Access(instruction address)"],
                     "requires_faithful_fetches_and_switches":True,"app_invocations_per_slot":1,
                     "requires_qualified_client_and_helper_discipline":True,"deployed_observer_qualified":False},
            "parents_sha256":PINS,"inputs_sha256":{str(p.relative_to(ROOT)):sha(p) for p in local}}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client",type=Path)
    parser.add_argument("--verus",type=Path,default=os.getenv("ZDR_VERUS"))
    for tool in ("clang","lld","qemu"): parser.add_argument("--"+tool,type=Path,required=True)
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    if not args.verus: parser.error("source scripts/env.sh or pass --verus")
    for k in ("client","verus","clang","lld","qemu"):
        setattr(args,k,getattr(args,k).resolve())
    with tempfile.TemporaryDirectory(prefix="public-client-access-") as tmp:
        got=evidence(args,Path(tmp))
    data=json.dumps(got,sort_keys=True,indent=2)+"\n"
    if args.check:
        require(data==(HERE/"evidence.json").read_text(),"different public monitor evidence")
        print("Matched native client access monitor evidence")
    else:
        print(data,end="")
