"""Replay the bounded public-history-driven context loop on one sealed challenger."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile
import check_public_context_bootstrap as prior
import check_retained_packet_driver as retained

HERE,ROOT=prior.HERE,prior.ROOT
ARTICLE=HERE/"multi_context_setup.rs"
SLOTS=HERE/"multi_context_slots.rs"
VECTORS=HERE/"multi_context_setup_vectors.rs"
PINS={HERE/"public_context_bootstrap_evidence.json":"6a89065d06600fa323c972e0381290e970903cc813c7dcb3d30ebf1651b8853d",
      HERE/"retained_packet_driver_evidence.json":"d1e17ba9013bd4137e581cc95bd42e68dec5b97667a1f724012d53e11361fb06"}
SLOT_POST="""            query_driver::multi_count(old(d).snapshot())<=query_driver::multi_count(final(d).snapshot()),
            cmd==Command::Epoch && ACTION is Enrolled ==> query_driver::multi_count(final(d).snapshot())==ACTION->Enrolled_0 as nat+1,
            query_driver::multi_slots(old(self).initial@,old(d).snapshot()) && query_driver::multi_safe(old(self).initial@,cmd)
                ==> query_driver::multi_slots(old(self).initial@,final(d).snapshot()),
            query_driver::multi_slots(old(self).initial@,old(d).snapshot()) && cmd==Command::Epoch && ACTION is Enrolled
                ==> query_driver::multi_new(old(self).initial@,ACTION->Enrolled_0),
            query_driver::multi_boot(old(self).initial@,old(d).snapshot()) && query_driver::multi_unboot(cmd)
                ==> query_driver::multi_boot(old(self).initial@,final(d).snapshot()),
"""
def strengthen_bootstrap(path):
    original=path.read_text();text=original
    edits=(
        ("            final(self).orders@==old(self).orders@.push((cmd,out.0)),",SLOT_POST.replace("ACTION","out.0")),
        ("            final(self).rows@==old(self).rows@,\n    {self.step",SLOT_POST.replace("ACTION","act")),
        ("        let capture=duplicate(&data);","        proof{query_driver::multi_step(self.initial@,d.snapshot(),cmd);query_driver::multi_counts(self.initial@,d.snapshot(),cmd);}\n"),
        ("        terminal::<I,P::State>(mode,&out,final(j),challenge@,deployment,request,response),",
         "        query_driver::multi_slots(old(d).snapshot(),final(d).snapshot()),\n        mode==Mode::Next ==> query_driver::multi_boot(old(d).snapshot(),final(d).snapshot()),\n        match out{Status::Ready(ref o)=>query_driver::multi_new(old(d).snapshot(),o.claim.context) && o.claim.context<query_driver::multi_count(final(d).snapshot()),_=>true},\n"),
        ("    assert(j.rows@ =~= Seq::empty());assert(j.orders@ =~= Seq::empty());",
         "    proof{query_driver::multi_initial(d.snapshot());}\n"),
    )
    for anchor,addition in edits:
        if text.count(anchor)!=1:raise ValueError("ambiguous proof supplement")
        text=text.replace(anchor,addition+anchor)
    restored=text
    for _,addition in reversed(edits):restored=restored.replace(addition,"",1)
    if restored!=original:raise ValueError("executable bootstrap changed")
    path.write_text(text)
    return prior.packet.sha(prior.ARTICLE)


def stage(folder):
    entry,_=prior.stage(folder)
    strengthen_bootstrap(entry.with_name(prior.ARTICLE.name))
    shutil.copyfile(ARTICLE,entry.with_name(ARTICLE.name))
    with entry.open("a") as out:out.write('\ninclude!("'+ARTICLE.name+'");\n')
    return entry,entry.with_name(ARTICLE.name)


def staged_driver(p):
    prior.packet.stage_driver(p)
    source=p.read_text()
    anchor='#[verifier::rlimit(20)]\n    pub proof fn next('
    if source.count(anchor)!=1:raise ValueError("missing scheduler proof anchor")
    p.write_text(source.replace(anchor,anchor.replace("(20)","(80)"))+"\n"+prior.SLOTS.read_text()+"\n"+retained.SLOTS.read_text()+"\n"+SLOTS.read_text())


def driver(w,v):
    p=w/"multi_query_driver.rs";staged_driver(p)
    return prior.packet.strict([v,"--crate-type","lib","--crate-name","query_driver","--num-threads","1","--triggers-mode","silent",
        "--no-cheating","--compile","--export",w/"query_driver.vir","--out-dir",w,p],w)


def flags(w,v):
    args=prior.flags(w,v);args[args.index("--crate-name")+1]="multi_context_setup";return args


def parents(v):
    for path,pin in PINS.items():
        prior.packet.checked(path,pin)
        data=json.loads(path.read_bytes())
        for field in ("inputs_sha256","parents_sha256"):
            for name,digest in data[field].items():prior.packet.checked(ROOT/name,digest)
        for name,digest in data["tools_sha256"].items():prior.packet.checked(v.parent/name,digest)
    return json.loads((HERE/"public_context_bootstrap_evidence.json").read_bytes())


CASES=(
    ("run","restart_challenger_for_every_attempt","let m=if i==0{Mode::Fresh}else{Mode::Next};","let m=Mode::Fresh;"),
    ("run","ignore_public_early_stop","return Transcript{attempts,end:End::Policy};","return Transcript{attempts,end:End::Limit};"),
    ("run","make_terminal_history_open","let keep=matches!(status,Status::Ready(_));","let keep=true;"),
    ("extend_physical","drop_earlier_commands","orders(h.drop_last())+h.last().history.events@","h.last().history.events@"),
    ("extend_physical","ignore_unanswered_accepted_call","charge(h.drop_last())+mode(h.len() as int-1).charges(&h.last().status)",
     "charge(h.drop_last())+if h.last().status is ContextSilent{0nat}else{mode(h.len() as int-1).charges(&h.last().status)}"),
    ("extend_public","use_final_history_for_every_choice","choice(k.choose(public(xs.take(i))),Some((#[trigger]xs[i]).request))","choice(k.choose(public(xs)),Some((#[trigger]xs[i]).request))"),
    ("opened","take_role_from_initial_snapshot","assert(s==query_driver::retained_context(pre,id));",
     "assert(s0==query_driver::retained_context(pre,id));"),
    ("append_evolution","reset_secret_state_between_blocks","pc::evolution(game,s,a+b)==pc::evolution(game,pc::evolution(game,s,a).0,b)",
     "pc::evolution(game,s,a+b)==pc::evolution(game,s,b)"),
    ("channel_bound","charge_context_as_a_second_start","channel_cost(h.drop_last(),ch)+bill(mode(h.len() as int-1),&h.last().status,ch)",
     "channel_cost(h.drop_last(),ch)+bill(Mode::Fresh,&h.last().status,ch)"),
)
def controls(w,v,entry):
    argv=[a for a in flags(w,v) if a!="--no-cheating"]
    path=entry.with_name(ARTICLE.name);original=path.read_text();results={}
    for f,name,old,new in CASES:
        if original.count(old)!=1:raise ValueError("ambiguous mutation "+name)
        path.write_text(original.replace(old,new))
        try:
            rc,log=prior.packet.capture([*argv,"--verify-only-module","multi_context","--verify-function","*"+f,entry],w,ok=False)
        finally:path.write_text(original)
        fail=re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied|invariant not satisfied[^\n]*)$",log,re.M)
        if (not rc or not fail or ARTICLE.name+":" not in log or not re.search(r"^verification results:: \d+ verified, [1-9]\d* errors?",log,re.M)
                or re.search(r"error\[E|resource limit|rlimit|timed? ?out|internal error",log,re.I)):
            raise ValueError("wrong rejection "+name+"\n"+log)
        results[name]=fail[1]
    return results


def vectors(w,v):
    with tempfile.TemporaryDirectory(prefix="multi-public-context-",dir=os.getenv("ZDR_EXEC_TMP","/tmp")) as t:
        out=Path(t)/"case"
        prior.packet.capture(["rustc","--edition=2021","-C","opt-level=s","-C","strip=symbols",
            "-L",f"dependency={w}","-L",f"dependency={v.parent}","--extern",f"vstd={v.parent}/libvstd.rlib",
            "--extern",f"public_context_bootstrap={w}/libmulti_context_setup.rlib","--extern",f"multi_context_setup={w}/libmulti_context_setup.rlib",
            "--extern",f"query_driver={w}/libquery_driver.rlib",VECTORS,"-o",out],w)
        _,text=prior.packet.capture([out],w)
    lines=text.strip().splitlines()
    if len(lines)!=11 or lines[5]!="5 Limit attempts=3 ready=3 setup_calls=7 suffix_calls=2" or lines[8]!="8 Terminal attempts=2 ready=1 setup_calls=4 suffix_calls=2":
        raise ValueError("unexpected multi-context native sample\n"+text)
    return lines


def finish(w,v,counts,nd):
    parent=parents(v)
    if prior.packet.sha(prior.ARTICLE)!=parent["staged_experiment_sha256"][str(prior.ARTICLE.relative_to(ROOT))]:raise ValueError("different restored bootstrap")
    if counts!=parent["strict_addressed_prerequisites"]:raise ValueError("different imports")
    if nd!=53:raise ValueError("different exact slot proof count")
    entry,_=stage(w/"join")
    n=prior.packet.strict([*flags(w,v),"--no-cheating","--compile","--out-dir",w,entry],w)
    native=vectors(w,v);neg=controls(w,v,entry)
    inputs=(Path(__file__).resolve(),ARTICLE,SLOTS,VECTORS,Path(prior.__file__),prior.ARTICLE,prior.VECTORS,prior.SLOTS,retained.SLOTS,
            ROOT/"proof/noise-packets/query_driver.rs")
    return {"parents_sha256":{str(p.relative_to(ROOT)):pin for p,pin in PINS.items()},
            "inputs_sha256":{str(p.relative_to(ROOT)):prior.packet.sha(p) for p in inputs},
            "tools_sha256":parent["tools_sha256"],"restored_bootstrap_sha256":prior.packet.sha(prior.ARTICLE),"staged_experiment_sha256":prior.joint.staged_sources(w/"join"),
            "selected_game_sha256":parent["selected_game_sha256"],"staged_query_driver_sha256":prior.packet.sha(w/"multi_query_driver.rs"),"strict_addressed_prerequisites":counts,
            "strict_query_driver":nd,"strict_multi_context_setup":n,"semantic_controls":neg,"vectors":native}

if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__);cli.add_argument("--verus",type=Path,default=os.getenv("ZDR_VERUS"))
    args=cli.parse_args()
    if not args.verus:cli.error("supply --verus or source scripts/env.sh")
    with tempfile.TemporaryDirectory(prefix="multi-context-setup-") as tmp:
        w=Path(tmp);v=args.verus.resolve();parents(v)
        receipt=finish(w,v,prior.joint.dependencies(w,v),driver(w,v))
    print(json.dumps(receipt,indent=2,sort_keys=True))
