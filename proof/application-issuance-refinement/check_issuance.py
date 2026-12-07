"""Verify the restricted issuer interface on the original adaptive setup program."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
IDEAL = ROOT / "proof/ideal-attestation"
sys.path.insert(0, str(IDEAL))
import check_multi_context_setup as parent

PARENT = IDEAL / "multi_context_setup_evidence.json"
PARENT_SHA = "607d3b5fd0cc60f15f4818166e887179ec4a41fbe0412951ec1a61eb922cc03c"
ARTICLE = HERE / "refinement.rs"
packed = parent.prior.packet


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def augment(path, additions):
    original = path.read_text()
    source = original
    for anchor, supplement in additions:
        if source.count(anchor) != 1 or supplement in source:
            raise ValueError("ambiguous proof supplement: " + anchor)
        source = source.replace(anchor, supplement + anchor)
    restored = source
    for _, supplement in reversed(additions):
        restored = restored.replace(supplement, "", 1)
    if restored != original:
        raise ValueError("proof supplement touched ordinary code")
    path.write_text(source)


def stage(directory):
    entry, multi = parent.stage(directory)
    base = json.loads(PARENT.read_bytes())
    sources = parent.prior.joint.staged_sources(directory)
    if sources != base["staged_experiment_sha256"]:
        raise ValueError("unexpected parent stage")
    boot = entry.with_name("public_context_bootstrap.rs")
    enrich = "super::issuance_refinement"
    query = f"{enrich}::query::<I>(mode,challenge@,deployment,request,response,"
    augment(boot, [
        ("        terminal::<I,P::State>(mode,&out,final(j),challenge@,deployment,request,response),",
         f"        {query}final(j).orders@,final(j).rows@).is_some() == {enrich}::reached(out),\n"),
        ("    let formed=form(issuer,id,nonce,key,deployment,request,response);",
         f"""    proof {{
        {enrich}::fixed_array(nonce);
        {enrich}::fixed_array(key);
        assert({query}j.orders@,j.rows@)==Some(claim));
    }}
"""),
    ])
    augment(multi, [
        ("        post::<P>(&t,limit as nat,old(d).snapshot(),old(q).calls@,old(p).invocations(),old(p).state(),",
         f"""        {enrich}::legal_history::<I>(public(t.attempts@)),
        {enrich}::view(final(issuer).activity()) == {enrich}::view(old(issuer).activity())
                + {enrich}::history::<I>(public(t.attempts@)),
"""),
        ("    let mut attempts:Vec<Attempt>=Vec::new();",
         f"    let ghost initial_issuance = issuer.activity();\n"),
        ("        query_driver::multi_initial(s0);",
         f"        assert({enrich}::view(initial_issuance) + {enrich}::history::<I>(public(attempts@)) =~= {enrich}::view(initial_issuance));\n"),
        ("            attempts.len()==i,all_ready(attempts@),selected(policy,attempts@),sourced::<I>(attempts@),d.valid(),",
         f"            {enrich}::legal_history::<I>(public(attempts@)),\n            initial_issuance == old(issuer).activity(),\n            {enrich}::view(issuer.activity()) == {enrich}::view(initial_issuance) + {enrich}::history::<I>(public(attempts@)),\n"),
        ("        let status=pc::bootstrap_from(issuer,book,d,q,p,&mut j,",
         "        let ghost before_issuance=issuer.activity();\n"),
        ("        assert(per::<I>(i as int,a));",
         f"        proof {{ {enrich}::record::<I>(m,a,before_issuance,issuer.activity()); }}\n"),
        ("            extend_public::<I,K>(policy,prev,h);",
         f"            {enrich}::extend::<I>(prev,h,initial_issuance,before_issuance,issuer.activity());\n"),
    ])
    shutil.copyfile(ARTICLE, entry.with_name(ARTICLE.name))
    with entry.open("a") as out:
        out.write('\ninclude!("refinement.rs");\n')
    return entry


def flags(w,v):
    return parent.flags(w,v)


CONTROLS = (
    ("authorize_before_context_feedback", "issuance_refinement", "prepare",
     "let (k,feedback) = match m { Mode::Fresh => (1usize,4usize), Mode::Next => (0,2) };",
     "let (k,feedback) = match m { Mode::Fresh => (1usize,3usize), Mode::Next => (0,1) };"),
    ("use_challenge_in_place_of_context_key", "issuance_refinement", "prepare",
     "Some(Claim{context:id,challenge,key,deployment:r.deployment,",
     "Some(Claim{context:id,challenge,key:challenge,deployment:r.deployment,"),
    ("deny_document_after_permit", "issuance_refinement", "record",
     "let permitted = a.result != ResultCode::Denied;", "let permitted = false;"),
    ("publish_header_as_evidence", "issuance_refinement", "record",
     "VisibleOperation::Evidence(a.offer.unwrap().1.skip(176))",
     "VisibleOperation::Evidence(a.offer.unwrap().1)"),
    ("report_malformed_as_missing", "issuance_refinement", "record",
     "ResultCode::BadEvidence => VisibleOperation::Malformed,",
     "ResultCode::BadEvidence => VisibleOperation::Unavailable,"),
    ("allow_future_packets_into_ideal_action", "issuance_refinement", "cut",
     "else {(m.before_context()+1) as int})}", "else {a.packets.len() as int})}"),
    ("discard_earlier_attempts", "issuance_refinement", "extend",
     "history::<I>(xs.drop_last())+segment::<I>", "segment::<I>"),
    ("restart_capability_at_initial_state", "issuance_refinement", "stateful",
     "((prior,()),private[k],p,(coins[k],()))", "((f,()),private[k],p,(coins[k],()))"),
)


def controls(w,verus,entry):
    source=entry.with_name(ARTICLE.name)
    original=source.read_text()
    args=[arg for arg in flags(w,verus) if arg!="--no-cheating"]
    result={}
    for name,module,function,before,after in CONTROLS:
        if original.count(before)!=1:
            raise ValueError("ambiguous mutation " + name)
        source.write_text(original.replace(before,after))
        try:
            status,log=packed.capture([*args,"--verify-only-module",module,"--verify-function",
                                      "*"+function,entry],w,ok=False)
        finally:
            source.write_text(original)
        error=re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)$",log,re.M)
        summary=re.search(r"^verification results:: \d+ verified, [1-9]\d* errors?",log,re.M)
        if (not status or not error or not summary or ARTICLE.name+":" not in log
                or re.search(r"error\[E|resource limit|rlimit|timed? ?out|internal error",log,re.I)):
            raise ValueError("wrong rejection for "+name+"\n"+log)
        result[name]=error[1]
    return result


def vectors(w,verus):
    # rustc output must be executable even if the chosen scratch mount is noexec.
    with tempfile.TemporaryDirectory(prefix="issuance-vectors-",dir=os.getenv("ZDR_EXEC_TMP","/tmp")) as tmp:
        binary=Path(tmp)/"probe"
        env=dict(os.environ,ISSUANCE_PUBLIC_FIXTURE=str(parent.prior.VECTORS))
        subprocess.run(["rustc","--edition=2021","-C","opt-level=s","-C","strip=symbols",
            "-L",f"dependency={w}","-L",f"dependency={verus.parent}",
            "--extern",f"vstd={verus.parent}/libvstd.rlib",
            "--extern",f"public_context_bootstrap={w}/libmulti_context_setup.rlib",
            "--extern",f"query_driver={w}/libquery_driver.rlib",str(HERE/"vectors.rs"),"-o",str(binary)],
            env=env,check=True)
        output=subprocess.check_output([binary],text=True).splitlines()
    if len(output)!=14:
        raise ValueError("incomplete public fixtures")
    return output


def finish(w,verus,counts,nd):
    base=json.loads(PARENT.read_bytes())
    if counts!=base["strict_addressed_prerequisites"] or nd!=base["strict_query_driver"]:
        raise ValueError("different prerequisite proof counts")
    entry=stage(w/"join")
    strict=packed.strict([*flags(w,verus),"--no-cheating","--compile","--out-dir",w,entry],w)
    return receipt(w,verus,entry,base,counts,nd,strict)


def receipt(w,verus,entry,base,counts,nd,strict):
    return {
        "claim":"For each adaptive setup, the original restricted issuer receives the public pre-issuance query. Its normalized ordered activity is reconstructed from the canonical public transcript.",
        "parents_sha256":{str(PARENT.relative_to(ROOT)):PARENT_SHA},
        "inputs_sha256":{str(p.relative_to(ROOT)):sha(p) for p in (
            Path(__file__).resolve(),ARTICLE,HERE/"vectors.rs",parent.ARTICLE,parent.prior.ARTICLE,
            parent.prior.VECTORS,IDEAL/"joint_environment.rs",ROOT/"tee/boundary/src/preimage.rs",
            ROOT/"tee/boundary/src/offer.rs")},
        "tools_sha256":base["tools_sha256"],"selected_game_sha256":base["selected_game_sha256"],
        "strict_addressed_prerequisites":counts,"strict_query_driver":nd,"strict_join":strict,
        "staged_sha256":{p.name:sha(p) for p in (entry,entry.with_name(ARTICLE.name),
                          entry.with_name(parent.ARTICLE.name),entry.with_name(parent.prior.ARTICLE.name))},
        "semantic_controls":controls(w,verus,entry),"public_fixtures":vectors(w,verus),
        "stateful_discrepancy":"A differing normalized log requires a reached query with different normalized capability feedback at the evolving ideal state.",
        "ideal_release":"An unreached query requires no outcome agreement. For a reached query the abstract provider supplies denial, absence, malformed, or the exact published evidence.",
    }


def check(verus):
    if sha(PARENT)!=PARENT_SHA:
        raise ValueError("adaptive setup parent changed")
    parent.parents(verus)
    with tempfile.TemporaryDirectory(prefix="issuer-refinement-") as tmp:
        w=Path(tmp)
        counts=parent.prior.joint.dependencies(w,verus)
        nd=parent.driver(w,verus)
        return finish(w,verus,counts,nd)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--verus",type=Path,default=os.getenv("ZDR_VERUS"))
    args=cli.parse_args()
    if not args.verus:
        cli.error("source scripts/env.sh or supply --verus")
    print(json.dumps(check(args.verus.resolve()),sort_keys=True,indent=2))
