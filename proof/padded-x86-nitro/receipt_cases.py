"""Instantiate the receipt-law tests with bytes from both measured relay traces."""
import hashlib
import json
from pathlib import Path

import relay_session

HERE = Path(__file__).resolve().parent


def syscall_cases():
    path=HERE/"kernel-receipt-return-evidence.json"
    replay=json.loads(path.read_bytes())
    sources=[path]
    for name,digest in replay["inputs_sha256"].items():
        source=HERE/name
        if hashlib.sha256(source.read_bytes()).hexdigest()!=digest:
            raise ValueError("different receipt syscall replay input "+name)
        sources.append(source)
    frames=relay_session.session.returns.frames((HERE/"packet-session/public-frames.bin").read_bytes())
    expected=bytes.fromhex(frames[6]["wire_hex"])
    literal=lambda data:"seq!["+ ",".join(f"{v}u8" for v in data)+"]"
    code=[]
    labels={}
    schedules=[("closed_before",replay["captured_prefix_schedules"][0]),
               ("closed_after",replay["captured_prefix_schedules"][1]),
               ("still_open",replay["captured_prefix_open"])]
    for schedule,trace in schedules:
        done=schedule!="still_open"
        reads=trace["reads"]
        expected_reads=[[4,4],[32,31]]+([[1,0]] if done else [])
        if reads!=expected_reads or (not done and trace["pending_demand"]!=1):
            raise ValueError("different stopped receipt replay")
        count=sum(n for _,n in reads)
        label="Refused" if done else "Pending"
        if trace["confirmed"]!=(False if done else None):
            raise ValueError("different stopped receipt status")
        cut=(f"Cut{{queued:{literal(expected[:count])},expected:{literal(expected)},"
             f"low:{count},high:{count},returned:Some({str(done).lower()})}}")
        code.append(f"""
pub proof fn syscall_{schedule}<T>(v:T,rs:Seq<Seq<Status>>,l:Fine<T>,f:spec_fn(Atom<T>)->bool)
    ensures ({{
        let c={cut};
        let (a,b)=sides(group(v,rs),l,|_:Atom<T>|true);
        &&& possible(c,Status::{label})
        &&& forall|s:Status| #[trigger] possible(c,s) ==> s==Status::{label}
        &&& group_cost(v,seq![c],rs,l,f)==q::surplus(a-b)
    }})
{{
    let c={cut};
    assert(c.expected.take(4) =~= seq![0u8,0u8,0u8,32u8]);
    unique_status(c,Status::{label});
    assert forall|s:Status| #[trigger] possible(c,s) implies s==Status::{label} by {{unique_status(c,s);}}
    assert forall|i:int| 0<=i<1 implies resolved(#[trigger] seq![c][i]) by {{assert(i==0);}}
    resolved_group(v,seq![c],rs,l,f);
}}
""")
        labels[schedule]=label
    return code,labels,sources


def stage():
    code = []
    reports = {}
    sources = [Path(__file__),HERE/"relay_session.py"]
    for archive_name,record_name in (("receipt-cut-session","receipt-cut-evidence.json"),
                                     ("relay-session","relay-session-evidence.json")):
        path = HERE/record_name
        archive = HERE/archive_name
        report = json.loads(path.read_bytes())
        session = report.get("session",report)
        sources.append(path)
        for name,digest in session["archive_sha256"].items():
            item = archive/name
            if hashlib.sha256(item.read_bytes()).hexdigest()!=digest:
                raise ValueError("different relay archive")
            sources.append(item)
        frames = relay_session.session.returns.frames((archive/"public-frames.bin").read_bytes())
        packets = [bytes.fromhex(f["wire_hex"]) for f in frames]
        expected = (32).to_bytes(4,"big")+hashlib.sha256(packets[5][4:]).digest()
        if packets[6]!=expected:
            raise ValueError("different emitted receipt")
        limit = report.get("vsock_accepted_receipt_bytes",36)
        trace = relay_session.transfers(archive,session["cid"],limit)
        sent = sum(n for kind,_,n in trace["client-to-service"] if kind=="sendto")
        high = sent-sum(map(len,packets[:6:2]))
        if high!=limit or high not in (35,36):
            raise ValueError("unexpected VSOCK extent")
        def literal(data):
            return "seq!["+ ",".join(f"{v}u8" for v in data)+"]"
        template = """
pub proof fn relay_HIGH<T>(v:T,rs:Seq<Seq<Status>>,l:Fine<T>)
    ensures ({
        let c=Cut{queued:SEEN,expected:DIGEST,low:0,high:HIGH,returned:None};
        let g=group(v,rs);let yes=|_:Atom<T>|true;let (a,b)=sides(g,l,yes);
        let test=|k:Atom<T>|k.1[0]==Status::Confirmed;
        &&& valid(c) && possible(c,Status::Pending) && possible(c,Status::Refused)
        &&& possible(c,Status::Confirmed)==FULL
        &&& group_cost(v,seq![c],rs,l,test)==q::surplus(a-b)+EXTRA
    })
{
    let c=Cut{queued:SEEN,expected:DIGEST,low:0,high:HIGH,returned:None};
    let test=|k:Atom<T>|k.1[0]==Status::Confirmed;
    assert(c.expected.take(4) =~= seq![0u8,0u8,0u8,32u8]);
    if HIGH==36 {assert(c.queued.take(36) =~= c.expected);}
    assert(valid(c) && possible(c,Status::Confirmed)==FULL);
    PROOF
}
"""
        proof = ("short_forward(v,c);" if high<36 else """
    let p=seq![Status::Pending];let y=seq![Status::Confirmed];
    assert(feasible(seq![c],p) && feasible(seq![c],y)) by {
        assert forall|i:int| 0<=i<1 implies possible(seq![c][i],#[trigger] p[i]) by {assert(i==0);}
        assert forall|i:int| 0<=i<1 implies possible(seq![c][i],#[trigger] y[i]) by {assert(i==0);}
    }
    assert(test((v,p))!=test((v,y)));
    assert(!decided(v,seq![c],test));
""")
        code.append(template.replace("HIGH",str(high)).replace("SEEN",literal(expected[:high]))
                    .replace("DIGEST",literal(expected)).replace("FULL",str(high==36).lower())
                    .replace("EXTRA","(if a<b {a} else {b})" if high==36 else "0").replace("PROOF",proof))
        reports[archive_name] = {"forwarded":high,"confirmed_feasible":high==36,
                                 "pending_feasible":True,"refusal_feasible":True}
    syscall,labels,inputs=syscall_cases()
    reports["packet-session-recvmsg-replay"]=labels
    return "\n".join(code+syscall),reports,sources+inputs
