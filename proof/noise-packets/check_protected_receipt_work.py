#!/usr/bin/env python3
"""Join the receipt work trace and private result ticket on one authorized scheduler."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

import check_protected_conversation as conversation
import check_service_receipt_observation as receipt
from check_executable_observer import capture, sha, strict
from check_application_scheduler import check_hash
from check_response_authority import strengthen

HERE, ROOT = conversation.HERE, conversation.ROOT
PROTECTED = HERE / "protected_conversation_evidence.json"
OBSERVED = HERE / "service_receipt_observation_evidence.json"
ARTICLE = HERE / "protected_receipt_work.rs"
PATCH = HERE / "protected_receipt_work.patch"
VECTORS = HERE / "protected_receipt_work_vectors.rs"
EXPECTED = "seven protected schedules, exact service hash inputs, terminal retries and private result gated by client flush"


def stage(work):
    check_hash(PROTECTED,"d29272450bd3d4529f66d8d09605be15182753541857bec94199bb720d935a58")
    check_hash(OBSERVED,"40f05c7e3bb1e0b5327826bdc8aa6abbbac219628048cd7bed13f35d521f93f1")
    for evidence in (PROTECTED,OBSERVED):
        for name,digest in json.loads(evidence.read_bytes())["input_sha256"].items():
            check_hash(ROOT / name,digest)
    private = conversation.stage(work / "protected")
    current = receipt.stage(work / "observed")
    for src,evidence in ((private,PROTECTED),(current,OBSERVED)):
        for name,digest in json.loads(evidence.read_bytes())["staged_sha256"].items():
            check_hash(src.with_name(name),digest)
    for p in private.parent.glob("*.rs"):
        if p.name not in ("application_frame.rs","application_lane.rs",current.name):
            shutil.copyfile(p,current.with_name(p.name))

    # The authority and conversation stages append their methods to the shared
    # first-flight baseline and strengthen four existing query postconditions.
    # Retain the whole instrumented scheduler. Reapply those postconditions and
    # append the exact validated protected suffixes, including the client ticket.
    for name, methods in (
        ("application_frame.rs", ()),
        ("application_lane.rs", (("received<","sessions"),("seal<","sessions"))),
        (current.name, (("advance(","sessions"),("step(","self"))),
    ):
        base = (HERE / name).read_text()
        path = current.with_name(name)
        instrumented = path.read_text()
        for method, arg in methods:
            after,before=f"final({arg}).applications()",f"old({arg}).applications()"
            clause=f"{after} != {before} ==> {after}.last().0.channel == {after}.last().1.channel_spec()"
            base = strengthen(base,method,clause)
            instrumented = strengthen(instrumented,method,clause)
            if method=="step(":
                instrumented = strengthen(instrumented,"observed_step(",clause)
        protected = private.with_name(name).read_text()
        if not protected.startswith(base+"\n"): raise ValueError(f"changed common source prefix in {name}")
        path.write_text(instrumented+protected[len(base):])
    capture(["patch","-p1","--fuzz=0","--batch","-i",PATCH],current.parent)
    with current.open("a") as f:
        f.write("\n"+ARTICLE.read_text())
    return current


def runtime(work,verus,rustc,root):
    previous = conversation.runtime(work,verus,rustc,root)
    base = (HERE / "application_scheduler_vectors.rs").read_text().split("fn requests() {",1)[0]
    anchor = "fn digest(bytes: &[u8]) -> [u8; 32] {"
    if base.count(anchor)!=1: raise ValueError("changed recording fixture")
    base=base.replace(anchor,anchor+" HASH_INPUTS.with(|h|h.borrow_mut().push(bytes.to_vec()));")
    service=(HERE / "response_authority_vectors.rs").read_text().split("fn trial(",1)[0]
    helpers=(HERE / "protected_conversation_vectors.rs").read_text().split("fn conversation(",1)[0]
    file=work/"joined.rs"
    file.write_text(base+service+helpers+VECTORS.read_text())
    deps=["-L",f"dependency={verus.parent}","-L",f"dependency={work}"]
    capture([rustc,"--edition=2021",*deps,"--extern",f"application_scheduler={work}/libapplication_scheduler.rlib",
             "--extern",f"confined_boundary={work}/libconfined_boundary.rlib","-o",work/"joined-vectors",file],work)
    observed=capture([work/"joined-vectors"],work)[1].strip()
    if observed!=EXPECTED or previous!=conversation.EXPECTED: raise ValueError("unexpected joined runtime coverage")
    return {"protected":previous,"receipt_and_result":observed}


CONTROLS = {
    "point_to_the_previous_game_row": ("serve","self.origin=Ghost(Some(self.applications().len()-1));",
                                      "self.origin=Ghost(Some(self.applications().len()-2));"),
    "observe_the_attempt_instead_of_the_responder_epoch": ("observed_wire",
        "let out=self.owner.inner.observed_step(side,if matches!(side,Side::Client){self.attempt}else{self.service.context},event,report);",
        "let out=self.owner.inner.observed_step(side,self.attempt,event,report);"),
    "release_on_service_hash_before_client_flush": ("observed_wire",
        "if flush && matches!(out,Outcome::Applied(true)) && self.pending.is_some() &&\n"
        "            matches!(self.status(Side::Client),Position::Application(Stage::Done)) {",
        "if (flush || report.is_some()) && matches!(out,Outcome::Applied(true)) && self.pending.is_some() {"),
}


def reject(work,root,flags):
    source=root.read_text()
    methods=list(re.finditer(r"^[ \t]*(?:pub )?(?:proof )?fn (\w+)[<(]", source, re.M))
    results={}
    for label,(method,old,new) in CONTROLS.items():
        if source.count(old)!=1: raise ValueError("ambiguous mutation "+label)
        site=source.index(old)
        i=max(i for i,m in enumerate(methods) if m.start()<=site)
        if methods[i][1]!=method: raise ValueError("mutation outside expected function")
        lo=source.count("\n",0,methods[i].start())+1
        hi=source.count("\n",0,methods[i+1].start())+1 if i+1<len(methods) else source.count("\n")+2
        root.write_text(source.replace(old,new))
        try:
            status,log=capture([*flags,root],work,ok=False)
        finally:
            root.write_text(source)
        rows=re.findall(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)"
                        r"\n\s*--> [^\n]*application_scheduler\.rs:(\d+):\d+",log,re.M)
        localized=sorted({kind for kind,line in rows if lo<=int(line)<hi})
        if (not status or not localized or not re.search(r"^verification results:: \d+ verified, [1-9]\d* errors?$",log,re.M)
                or re.search(r"timeout|timed out|rlimit|resource limit|partial verification|error\[E",log,re.I)):
            raise ValueError(f"expected semantic rejection in {method} for {label}\n{log}")
        results[label]={"method":method,"diagnostics":localized}
    return results


def run(work,verus,rustc):
    root=stage(work)
    tools=json.loads(PROTECTED.read_bytes())["tool_sha256"]
    for name,digest in tools.items(): check_hash(verus.parent/name,digest)
    flags=[verus,"--crate-type","lib","--no-cheating","--triggers-mode","silent","--num-threads","4"]
    boundary=work/"boundary"
    boundary.mkdir()
    prod=strict([*flags,"--crate-name","confined_boundary","--compile","--export",boundary/"boundary.vir",
                 "--out-dir",boundary,conversation.service.BOUNDARY/"lib.rs"],work)
    combined=[*flags,"--crate-name","joined","--import",f"confined_boundary={boundary}/boundary.vir",
              "--extern",f"confined_boundary={boundary}/libconfined_boundary.rlib","--out-dir",work]
    count=strict([*combined,root],work)
    if (prod,count)!=(682,213): raise ValueError(f"unexpected proof coverage {prod}/{count}")
    observed=runtime(work,verus,rustc,root)
    negative=reject(work,root,combined)
    files=(Path(__file__),ARTICLE,PATCH,VECTORS,PROTECTED,OBSERVED,HERE/"check_protected_conversation.py",
           HERE/"check_service_receipt_observation.py",HERE/"check_response_authority.py")
    return {"verified_production_boundary":prod,"verified_joined_items":count,"runtime":observed,
            "semantic_controls":negative,"erased_controls":json.loads(PROTECTED.read_bytes())["erased_api_controls"],
            "input_sha256":{str(p.resolve().relative_to(ROOT)):sha(p) for p in files},
            "staged_sha256":{p.name:sha(p) for p in sorted(root.parent.glob("*.rs"))},
            "tools_sha256":tools,"rustc":capture([rustc,"-Vv"],work)[1].strip()}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS"))
    parser.add_argument("--rustc",default="rustc")
    args=parser.parse_args()
    if not args.verus: parser.error("source scripts/env.sh or supply --verus")
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(run(Path(tmp),args.verus.resolve(),args.rustc),indent=2,sort_keys=True))
