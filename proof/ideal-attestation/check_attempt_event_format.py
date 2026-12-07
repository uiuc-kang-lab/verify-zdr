#!/usr/bin/env python3
"""Verify the per-attempt event format on the actual acquired and retained setup."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

import check_recorded_setup_export as prior
from setup_population_certificate_data import canonical, load_json

HERE, ROOT = prior.HERE, prior.ROOT
ARTICLE=HERE/'attempt_event_format.rs'
ACCESS=HERE/'attempt_event_format_access.rs'
VECTORS=HERE/'attempt_event_format_vectors.rs'
CODEC=HERE/'attempt_event_format_codec.py'
SAMPLES=HERE/'attempt_event_format_samples.json'
PARENT=HERE/'recorded_setup_export_evidence.json'
PIN='55a0b83f193db5d922f24024a9052edd2fe0f876032be13ff8d8e2ea8f14240f'
p=prior.packet

def parents(v):
    prior.parents(v);p.checked(PARENT,PIN);old=json.loads(PARENT.read_text())
    for name,digest in (old['parents_sha256']|old['inputs_sha256']).items():p.checked(ROOT/name,digest)
    for name,digest in old['tools_sha256'].items():p.checked(v.parent/name,digest)
    return old

def stage(bundle):
    entry=prior.stage(bundle);old=json.loads(PARENT.read_text())
    p.checked(entry,old['staged_entry_sha256'])
    p.checked(entry.with_name('sequential_packet_driver.rs'),old['staged_sequential_driver_sha256'])
    target=entry.with_name(prior.ARTICLE.name);p.checked(target,p.sha(prior.ARTICLE))
    contents=target.read_text();at=contents.rfind('}');addition='\ninclude!("'+ACCESS.name+'");\n'
    if at<0 or contents[at+1:].strip() or addition in contents:raise ValueError('unexpected parent module boundary')
    target.write_text(contents[:at]+addition+contents[at:])
    if target.read_text().replace(addition,'',1)!=contents:raise ValueError('changed original exporter')
    for src in (ACCESS,ARTICLE):shutil.copyfile(src,entry.with_name(src.name))
    with entry.open('a') as f:f.write('\ninclude!("'+ARTICLE.name+'");\n')
    return entry

def flags(w,v):
    args=prior.flags(w,v);args[args.index('--crate-name')+1]='attempt_event_format'
    return args

def expected():
    from attempt_event_format_codec import encode_attempt
    out=prior.expected()
    if canonical(load_json(prior.SAMPLES))!=canonical(out):
        raise ValueError("historical fixture differs from the specified finite law")
    out["label_codec"]="attempt-event-v1"
    for r in out["rows"]:r["history"]=[encode_attempt(a) for a in r["attempts"]]
    return out


CASES=(
    ("tag","collide_unary_and_pair","Term::One(x)=>seq![4u8]+wire(*x)","Term::One(x)=>seq![5u8]+wire(*x)"),
    ("write","discard_high_word_bytes","out.extend_from_slice(&b);","out.extend_from_slice(&b[..1]);"),
    ("observed_status","mark_silence_ready","pc::Status::PrologueSilent(o)=>(15,with_offer(o))","pc::Status::PrologueSilent(o)=>(18,with_offer(o))"),
    ("event","drop_actual_orders","Event{result,body:four(req,offer,os,ps)}","Event{result,body:four(req,offer,Term::Nil,ps)}"),
    ("roundtrip","exchange_request_and_response","request:num(r.2) as u32,response:num(r.3) as u32","request:num(r.3) as u32,response:num(r.2) as u32"),
    ("packet_back","erase_silent_versus_empty","reply:read_option(p.3)","reply:Some(Seq::empty())"),
    ("prefix","look_ahead_to_end","t.attempts.map(|_:int,a:mc::PublicAttempt|make::<H>(a))",
        "if t.end==mc::End::Policy{Seq::empty()}else{t.attempts.map(|_:int,a:mc::PublicAttempt|make::<H>(a))}"),
    ("terminal","let_horizon_mask_terminal","h.len()>0 && h.last().result!=18{mc::End::Terminal","h.len()>0 && h.len()!=H && h.last().result!=18{mc::End::Terminal"),
    ("terminal","open_unfinished_ready_prefix","h.len()>0 && h.len()==H && h.last().result==18}","h.len()>0 && h.last().result==18}"),
    ("acquire","reset_the_horizon","(e,c,k,H,issuer,book,port,words)","(e,c,k,0,issuer,book,port,words)"),
)

def controls(w,v,entry):
    path=entry.with_name(ARTICLE.name);original=path.read_text();out={}
    for function,name,before,after in CASES:
        if original.count(before)!=1:raise ValueError("ambiguous mutation "+name)
        path.write_text(original.replace(before,after))
        try:
            rc,log=p.capture([*flags(w,v),"--verify-only-module","attempt_event_format",
                              "--verify-function","*"+function,entry],w,ok=False)
        finally:path.write_text(original)
        semantic=re.search(r"^error: (assertion failed|precondition not satisfied|postcondition not satisfied|invariant not satisfied at end of loop body)$",log,re.M)
        if (not rc or not semantic or ARTICLE.name+":" not in log
                or not re.search(r"^verification results:: \d+ verified, [1-9]\d* errors?",log,re.M)
                or re.search(r"error\[E|resource limit|rlimit|timed? ?out|timeout|internal error",log,re.I)):
            raise ValueError("unexpected control "+name+"\n"+log)
        out[name]=semantic[1]
    return out


def fixture(w,v):
    import attempt_event_format_codec as codec
    with tempfile.TemporaryDirectory(prefix="attempt-events-",dir=os.getenv("ZDR_EXEC_TMP","/tmp")) as tmp:
        exe=Path(tmp)/"events"
        p.capture(["rustc","--edition=2021","-C","opt-level=s","-C","strip=symbols","-L",f"dependency={w}",
                   "-L",f"dependency={v.parent}","--extern",f"vstd={v.parent}/libvstd.rlib",
                   "--extern",f"reached_packet_application={w}/libattempt_event_format.rlib",
                   "--extern",f"query_driver={w}/libquery_driver.rlib",VECTORS,"-o",exe],w)
        _,stdout=p.capture([exe],w)
    actual=w/"actual-attempt-events.json";actual.write_text(stdout);seen=load_json(actual)
    if canonical(seen)!=canonical(expected()) or canonical(seen)!=canonical(load_json(SAMPLES)):
        raise ValueError("compiled capture differs from the independently generated documents")
    rows=seen["rows"];horizon=2
    for row in rows:
        decoded=[codec.decode_event(a) for a in row["history"]]
        if (canonical(decoded)!=canonical(row["attempts"]) or codec.reason(row["history"],horizon)!=row["end"]
                or row["handoff"]!=(row["end"]=="Limit" and bool(decoded) and decoded[-1]["result"]==18)):
            raise ValueError("decoded capture or handoff disagrees")
    if not (rows[0]["history"][0]==rows[1]["history"][0]==rows[2]["history"][0]==rows[4]["history"][0]
            and all(rows[0]["history"][1]!=rows[i]["history"][1] for i in [1,2])
            and codec.reason([],0)=="Limit" and codec.reason([],horizon)=="Policy"):
        raise ValueError("prefix stability or empty-prefix stop incorrect")
    first=rows[0]["history"][0]
    for bad in ("00",first[:-2],first+"00","ff"+first[2:]):
        try:codec.decode_event(bad)
        except ValueError:continue
        raise ValueError("decoder accepted malformed event")
    return {"occurrence_weights":[row["weight"] for row in rows],"total_weight":sum(row["weight"] for row in rows),
            "ends":[row["end"] for row in rows],"handoffs":[row["handoff"] for row in rows],
            "attempt_counts":[len(row["history"]) for row in rows],"fixture_sha256":p.sha(SAMPLES),
            "codec":seen["label_codec"],"horizon":horizon,"scope":seen["scope"],
            "extra_checks":["scheduler refusal","empty population","empty policy stop","zero horizon",
                            "existing suffix uses same retained driver and port"]}


def after(w,v,deps,driver):
    prev=parents(v)
    if deps!=prev["strict_addressed_prerequisites"] or driver!=prev["strict_extended_query_driver"]:
        raise ValueError("different verifier prerequisites")
    p.checked(w/"multi_query_driver.rs",prev["staged_query_driver_sha256"])
    entry=stage(w/"attempt_format");n=p.strict([*flags(w,v),"--no-cheating","--compile","--out-dir",w,entry],w)
    if n<=prev["strict_joined_article"]:raise ValueError("missing new article obligations")
    positive=fixture(w,v);negative=controls(w,v,entry)
    paths=(Path(__file__).resolve(),ARTICLE,ACCESS,VECTORS,CODEC,SAMPLES,Path(prior.__file__),prior.WIRE,
           prior.base.seq.VECTORS,HERE/"setup_population_certificate_data.py")
    return {"inputs_sha256":{str(i.relative_to(ROOT)):p.sha(i) for i in paths},
            "parents_sha256":{str(PARENT.relative_to(ROOT)):PIN},"tools_sha256":prev["tools_sha256"],
            "selected_game_sha256":prev["selected_game_sha256"],"staged_entry_sha256":p.sha(entry),
            "staged_exporter_sha256":p.sha(entry.with_name(prior.ARTICLE.name)),
            "staged_query_driver_sha256":prev["staged_query_driver_sha256"],"strict_addressed_prerequisites":deps,
            "strict_extended_query_driver":driver,"strict_joined_article":n,"semantic_controls":negative,"public_fixture":positive}


def verify(w,v):
    parents(v)
    deps=prior.base.prior.joint.dependencies(w,v);driver=prior.base.seq.setup.driver(w,v)
    return after(w,v,deps,driver)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--verus",type=Path,default=os.getenv("ZDR_VERUS"))
    args=cli.parse_args()
    if not args.verus:cli.error("source scripts/env.sh or specify --verus")
    with tempfile.TemporaryDirectory(prefix="attempt-event-format-") as tmp:
        report=verify(Path(tmp),args.verus.resolve())
    print(json.dumps(report,indent=2,sort_keys=True))
