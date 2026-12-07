"""Instantiate addressed receipt replays from qualified native cuts."""
import json
from pathlib import Path

from paired_receipt import ARCHIVES, HERE, archived, sha


def stage():
    path=HERE/"paired-receipt-evidence.json"
    evidence=json.loads(path.read_bytes())
    sources=[Path(__file__).resolve(),path]
    for name,digest in evidence["inputs_sha256"].items():
        source=HERE/name
        if sha(source.read_bytes())!=digest:
            raise ValueError("different paired receipt input "+name)
        sources.append(source)
    if evidence["syscall"]!=45 or evidence["syscall_return_pc"]!="0xa8255":
        raise ValueError("different measured receive site")
    code=[]
    cases={}
    for run in evidence["runs"]:
        order=run["order"]
        policy=run["policy"]
        if sorted(order)!=list(range(len(ARCHIVES))) or policy not in ("honest","crossed","shutdown"):
            raise ValueError("unexpected paired schedule")
        frames=[archived(i) for i in order]
        receipts=[r for _,r in frames]
        first=int(receipts[1][-1]<receipts[0][-1])
        other=1-first
        if first!=run["first"] or run["recvfrom_probes"]!=[[0,32,0],[1,32,0],[0,1,31],[1,1,31],[other,1,31]]:
            raise ValueError("different addressed wait probes")
        events=run["public_events"]
        prefix=[["response",i,sha(frame)] for i,(frame,_) in enumerate(frames)]
        for i in range(2):
            prefix.extend([["send_header",i],["send_digest_prefix",i,31]])
        last={"honest":receipts[other][-1],"crossed":receipts[first][-1],"shutdown":None}[policy]
        if events!=prefix+[["last_byte",first,receipts[first][-1]],["peer_eof",first],
                           ["shutdown",other] if last is None else ["last_byte",other,last],["peer_eof",other]]:
            raise ValueError("different causal peer operations")
        cuts=run["local_cuts"]
        if len(cuts)!=3 or any(len(c)!=2 or any(s not in ("Pending","Refused","Confirmed") for s in c)
                               for c in cuts):
            raise ValueError("invalid native local statuses")
        def vector(values):
            return "seq!["+ ",".join(values)+"]"
        def states(values):
            return vector(["rc::Status::"+s for s in values])
        def literal(data):
            return vector([str(v)+"u8" for v in data])
        label=f"native_{order[0]}_{policy}"
        if label in cases:
            raise ValueError("duplicate paired schedule")
        cases[label]=cuts
        code.append(f"""
pub proof fn {label}<T>(v:T,rs:Seq<Seq<rc::Status>>,l:rc::Fine<T>,f:spec_fn(rc::Atom<T>)->bool)
    ensures ({{
        let frames=seq![{literal(receipts[0])},{literal(receipts[1])}];
        let start=seq![waiting(frames[0]),waiting(frames[1])];
        let p=suffix({first},Some({receipts[first][-1]}u8));
        let q=p+suffix({other},{'None' if last is None else f'Some({last}u8)'});
        &&& certified(v,start,seq![],{states(cuts[0])},rs,l,f)
        &&& certified(v,start,p,{states(cuts[1])},rs,l,f)
        &&& certified(v,start,q,{states(cuts[2])},rs,l,f)
    }})
{{
    let frames=seq![{literal(receipts[0])},{literal(receipts[1])}];
    let start=seq![waiting(frames[0]),waiting(frames[1])];
    let k={first}nat;let j={other}nat;
    let one=Some({receipts[first][-1]}u8);let two={'None' if last is None else f'Some({last}u8)'};
    let p=suffix(k,one);let q=p+suffix(j,two);
    assert(frames[0].take(4) =~= seq![0u8,0u8,0u8,32u8]);
    assert(frames[1].take(4) =~= seq![0u8,0u8,0u8,32u8]);
    reach_wait(frames[0]);reach_wait(frames[1]);
    assert forall|i:int| 0<=i<2 implies valid(#[trigger] start[i]) by {{assert(i==0 || i==1);}}
    let mid=start.update(k as int,finished(frames[k as int],one));
    finish_at(start,seq![],start,k,one,frames[k as int]);
    assert(seq![]+p =~= p);
    finish_at(start,p,mid,j,two,frames[j as int]);
    let end=mid.update(j as int,finished(frames[j as int],two));
    assert(statuses(start) =~= {states(cuts[0])});
    assert(statuses(mid) =~= {states(cuts[1])});
    assert(statuses(end) =~= {states(cuts[2])});
    stopped_group(v,start,seq![],rs,l,f);stopped_group(v,start,p,rs,l,f);stopped_group(v,start,q,rs,l,f);
}}
""")
    if len(cases)!=6:
        raise ValueError("missing paired schedule")
    return "\n".join(code),cases,sources
