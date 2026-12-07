#!/usr/bin/env python3
"""Replay the public document export on the original acquired packet setups."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

import check_setup_population as base
from setup_population_certificate_data import canonical, load_json

HERE, ROOT = base.HERE, base.ROOT
ARTICLE = HERE/"recorded_setup_export.rs"
LABEL = HERE/"recorded_setup_export_label.rs"
VECTORS = HERE/"recorded_setup_export_vectors.rs"
WIRE = HERE/"recorded_setup_export_json.rs"
SAMPLES = HERE/"recorded_setup_export_samples.json"
PARENT = HERE/"setup_population_evidence.json"
PIN = "8d82326c7ded9268fd7b8267d20bf70bf56462a01bf1a0c0537401ecde24a581"
packet = base.seq.setup.prior.packet


def parents(v):
    base.parents(v)
    packet.checked(PARENT,PIN)
    previous=base.seq.read(PARENT)
    for name,digest in (previous["parents_sha256"]|previous["inputs_sha256"]).items():
        packet.checked(ROOT/name,digest)
    for name,digest in previous["tools_sha256"].items():
        packet.checked(v.parent/name,digest)
    return previous


def stage(folder):
    entry=base.stage(folder)
    old=base.seq.read(PARENT)
    if base.prior.joint.staged_sources(folder/"measured")!=old["staged_experiment_sha256"]:
        raise ValueError("different complete setup population predecessor")
    # The existing acquire and finish bodies are kept verbatim. Only this
    # module can borrow the reached object's stored, public Format value.
    driver=entry.with_name("sequential_packet_driver.rs")
    original=driver.read_text()
    at=original.rfind("}")
    add='\ninclude!("'+LABEL.name+'");\n'
    if at<0 or original[at+1:].strip() or add in original:
        raise ValueError("unexpected sequential module boundary")
    driver.write_text(original[:at]+add+original[at:])
    if driver.read_text().replace(add,"",1)!=original:
        raise ValueError("sequential driver body changed")
    for source in (ARTICLE,LABEL):
        shutil.copyfile(source,entry.with_name(source.name))
    with entry.open("a") as stream:stream.write('\ninclude!("'+ARTICLE.name+'");\n')
    return entry


def flags(w,v):
    args=base.prior.flags(w,v);args[args.index("--crate-name")+1]="recorded_setup_export"
    return args


def expected():
    # Independent expansion of this finite toy input. Check the full bytes of
    # the actual source offer, each public order, every argument and each reply.
    from struct import pack

    def frame(b):
        return pack(">I",len(b))+b

    def attempt(side,i,deny,silent):
        key=bytes([side+i])*32
        challenge=bytes([9])*32
        binding=bytes([8])*32
        dep=[binding.hex()]*4
        offer=b"ZTO1"+key+binding*4+pack(">III",9,8,32)+challenge
        claim=dict(context=i,challenge=challenge.hex(),key=key.hex(),deployment=dep,request=9,response=8,binding=binding.hex())
        request=dict(challenge=challenge.hex(),deployment=dep,request=9,response=8)
        orders=[];packets=[]
        def invoke(ch,arguments,reply,abandon=False):
            orders.extend([[[2,ch,i,0],[3,ch,i,0]],[[3,ch,i,2 if abandon else 0],[2,0,0,0]]])
            packets.append(dict(call=[ch,i,0],address=[0,0,0,0] if ch==0 else [1,i+1,0,0],args=arguments,
                                reply=reply.hex() if reply is not None else None))
        if i==0:invoke(0,["unit"],bytes([side]))
        orders.append([[0,0,0,0],[1,0,i,0]])
        invoke(1,["unit"],key)
        if not deny:
            invoke(2,["prologue",binding.hex(),challenge.hex(),offer.hex()],None if silent else frame(challenge)+frame(offer),silent)
        return dict(request=request,result=11 if deny else 15 if silent else 18,
                    offer=None if deny else dict(claim=claim,bytes=offer.hex()),orders=orders,packets=packets)

    rows=[]
    for high,deny,silent,weight in [(False,False,False,3),(False,True,False,2),(False,False,True,1),
                                   (True,False,False,1),(False,False,False,0)]:
        side=7 if high else 3
        attempts=[attempt(side,0,False,False)]
        if not high:attempts.append(attempt(side,1,deny,silent))
        rows.append(dict(attempts=attempts,end="Policy" if high else "Terminal" if deny or silent else "Limit",
                         history=["0000" if high else "0002" if deny or silent else "0001"],
                         handoff=not (high or deny or silent),weight=weight))
    return dict(version=1,label_codec="u16-be",scope="deterministic toy acquisition",rows=rows)


CASES=(
    ("recorded_setup_export",ARTICLE,"packet","discard_actual_reply","args:o.body,reply:o.reply","args:o.body,reply:None"),
    ("recorded_setup_export",ARTICLE,"status","conflate_silent_and_ready","pc::Status::PrologueSilent(o)=>(15,Some(o))","pc::Status::PrologueSilent(o)=>(18,Some(o))"),
    ("recorded_setup_export",ARTICLE,"order_row","put_extra_bits_in_unused_public_slot","[2,channel_id(ch),k as u128,0]","[2,channel_id(ch),k as u128,17]"),
    ("recorded_setup_export",ARTICLE,"order_row","move_feedback_to_another_context","[3,channel_id(ch),k as u128,feedback_id(f)]","[3,channel_id(ch),0,feedback_id(f)]"),
    ("recorded_setup_export",ARTICLE,"attempt","drop_returned_offer","Attempt{request:a.request,result:r,offer,orders,packets}","Attempt{request:a.request,result:r,offer:None,orders,packets}"),
    ("recorded_setup_export",ARTICLE,"encode","guess_handoff","handoff:R::open(history)","handoff:false"),
    ("sequential_driver",LABEL,"public_label","replace_actual_format_label","self.history.as_slice()","&[]"),
    ("recorded_setup_export",ARTICLE,"acquire","export_unrelated_label","(t,r.public_label())","(t,&[])"),
    ("recorded_setup_export",ARTICLE,"histogram","erase_occurrence_weights","(public_row::<V,C>(ds[i]),xs[i].1)","(public_row::<V,C>(ds[i]),1nat)"),
    ("recorded_setup_export",ARTICLE,"restore","reset_private_initial_words","pc::evolution(P::game(),seed,packets(attempts)).0",
        "pc::evolution(P::game(),packet_reduction::Seed{inner:seed.inner,words:Seq::empty()},packets(attempts)).0"),
    ("recorded_setup_export",ARTICLE,"restore","replace_retained_snapshot","start:(d.label::<V,C>(),s,g)","start:(d.label::<V,C>(),query_driver::Snapshot::empty(e,c),g)"),
)


def controls(w,v,entry):
    results={}
    for module,source,function,name,old,new in CASES:
        path=entry.with_name(source.name);text=path.read_text()
        if text.count(old)!=1:raise ValueError("ambiguous mutation "+name)
        path.write_text(text.replace(old,new))
        try:
            rc,log=packet.capture([*flags(w,v),"--verify-only-module",module,"--verify-function","*"+function,entry],w,ok=False)
        finally:path.write_text(text)
        semantic=re.search(r"^error: (assertion failed|precondition not satisfied|postcondition not satisfied|invariant not satisfied at end of loop body)$",log,re.M)
        if (not rc or not semantic or source.name+":" not in log
                or not re.search(r"^verification results:: \d+ verified, [1-9]\d* errors?",log,re.M)
                or re.search(r"error\[E|resource limit|rlimit|timed? ?out|timeout|internal error",log,re.I)):
            raise ValueError("unexpected semantic control "+name+"\n"+log)
        results[name]=semantic[1]
    return results


def fixture(w,v):
    with tempfile.TemporaryDirectory(prefix="recorded-public-vector-",dir=os.environ.get("ZDR_EXEC_TMP","/tmp")) as tmp:
        exe=Path(tmp)/"vectors"
        packet.capture(["rustc","--edition=2021","-C","opt-level=s","-C","strip=symbols","-L",f"dependency={w}",
            "-L",f"dependency={v.parent}","--extern",f"vstd={v.parent}/libvstd.rlib",
            "--extern",f"reached_packet_application={w}/librecorded_setup_export.rlib","--extern",f"query_driver={w}/libquery_driver.rlib",
            VECTORS,"-o",exe],w)
        _,out=packet.capture([exe],w)
    file=w/"actual-public.json";file.write_text(out)
    seen=load_json(file);wanted=expected()
    if canonical(seen)!=canonical(wanted) or canonical(load_json(SAMPLES))!=canonical(wanted):
        raise ValueError("standalone fixture differs from the independently reconstructed public documents")
    weights=Counter()
    for r in seen["rows"]:
        weights[canonical({k:v for k,v in r.items() if k!="weight"})]+=r["weight"]
    return {"weighted_occurrences":[r["weight"] for r in seen["rows"]],"end_reasons":[r["end"] for r in seen["rows"]],
            "total_weight":sum(weights.values()),"positive_full_public_atoms":sum(x>0 for x in weights.values()),
            "schema_version":seen["version"],"label_codec":seen["label_codec"],"fixture_sha256":packet.sha(SAMPLES),
            "extra_checks":["zero capacity epoch refusal","empty batch","existing suffix consumes the same retained driver and port"]}


def evidence(w,v,deps,driver,entry,n,neg,vectors):
    prev=parents(v)
    if deps!=prev["strict_addressed_prerequisites"] or driver!=prev["strict_extended_query_driver"] or n<=prev["strict_joined_article"]:
        raise ValueError("different verifier graph")
    packet.checked(w/"multi_query_driver.rs",prev["staged_query_driver_sha256"])
    for path in (ARTICLE,LABEL):packet.checked(entry.with_name(path.name),packet.sha(path))
    inputs=(Path(__file__).resolve(),ARTICLE,LABEL,VECTORS,WIRE,SAMPLES,Path(base.__file__),base.seq.VECTORS,
            HERE/"setup_population_certificate_data.py")
    return {"inputs_sha256":{str(i.relative_to(ROOT)):packet.sha(i) for i in inputs},
            "parents_sha256":{str(PARENT.relative_to(ROOT)):PIN},"tools_sha256":prev["tools_sha256"],
            "selected_game_sha256":prev["selected_game_sha256"],"staged_query_driver_sha256":prev["staged_query_driver_sha256"],
            "staged_entry_sha256":packet.sha(entry),"staged_sequential_driver_sha256":packet.sha(entry.with_name("sequential_packet_driver.rs")),
            "strict_addressed_prerequisites":deps,"strict_extended_query_driver":driver,"strict_joined_article":n,
            "public_fixture":vectors,"semantic_controls":neg}


def verify(w,v):
    parents(v)
    deps=base.prior.joint.dependencies(w,v);driver=base.seq.setup.driver(w,v);entry=stage(w/"population")
    n=packet.strict([*flags(w,v),"--no-cheating","--compile","--out-dir",w,entry],w)
    return evidence(w,v,deps,driver,entry,n,controls(w,v,entry),fixture(w,v))


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--verus",type=Path,default=os.getenv("ZDR_VERUS"))
    args=cli.parse_args()
    if not args.verus:cli.error("source scripts/env.sh or specify --verus")
    with tempfile.TemporaryDirectory(prefix="recorded-public-acquisition-") as t:
        report=verify(Path(t),args.verus.resolve())
    print(json.dumps(report,sort_keys=True,indent=2))
