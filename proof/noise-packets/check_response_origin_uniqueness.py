#!/usr/bin/env python3
"""Join the executable public origin filter, exact enrollment and per-lane call budget."""

import argparse
import json
import os
from pathlib import Path
import re
import tempfile

import check_application_call_budget as budget
import check_application_identity as identity
import check_public_origin as public
from check_executable_observer import capture, sha, strict

HERE, ROOT = public.HERE, public.ROOT
ARTICLE = HERE / "response_origin_uniqueness.rs"
VECTORS = HERE / "response_origin_uniqueness_vectors.rs"
PARENTS = {
    "public_origin_evidence.json": "19aa4881739ef587b18ba19ac790684bf239c3d3665276b3fc20c49e3127fcb9",
    "application_call_budget_evidence.json": "7720de6c19ffc125015075e26eb3da84c745f0901dce245f25f53c12c03f370f",
    "application_identity_evidence.json": "c11101708bfc815b85aceb2171533834cc09b4dcf9d765b4acb3346d5f5e430b",
}
CONTROLS = {
    "allow_two_calls_per_lane": ("legal_receive_origin",
        "first::flight_history::on_port(self.applications(),ch,Some(id))<=1,",
        "first::flight_history::on_port(self.applications(),ch,Some(id))<=2,"),
    "client_attempt_instead_of_responder_context": ("legal_receive_origin",
        "counted_twice(rows,a,b,Input::ResponderSend,c.context)", "counted_twice(rows,a,b,Input::ResponderSend,c.session)"),
    "same_request_attempt": ("legal_receive_origin", "left.session!=right.session", "left.session==right.session"),
    "different_registered_context": ("legal_receive_origin",
        "reg.contexts[left.session as int]==ctx", "reg.contexts[left.session as int]!=ctx"),
    "replace_received_ciphertext": ("legal_receive_origin",
        "origins::published(rows[b])==Some((right,wire))", "origins::published(rows[b])==Some((right,wire.push(0u8)))"),
    "discard_returned_verdict": ("classified_origin", "let out=self.observed_origin(index);", "let out=None;"),
}


def checked(path, expected):
    if sha(path) != expected:
        raise ValueError("different pinned input: " + str(path))


def parent_reports(verus):
    reports = {}
    for n, digest in PARENTS.items():
        checked(HERE / n, digest)
        r = json.loads((HERE / n).read_bytes())
        for key, expected in (r.get("inputs_sha256") or r["input_sha256"]).items():
            checked((ROOT if "/" in key else HERE) / key, expected)
        for name, pin in r["tools_sha256"].items():
            checked(verus.parent / name, pin)
        reports[n] = r
    return reports


def stage(work, reports):
    pristine = work / "public"
    pristine.mkdir()
    boundary, old_root = public.stage(pristine)
    root = identity.stage_identity(work / "identity")
    folder = root.parent
    for key, expected in reports["application_identity_evidence.json"]["staged_sha256"].items():
        checked(folder / key, expected)

    # Compile exactly the equality function used by the pinned public filter.
    # This is the only dependency from the boundary crate on this path.
    policy = (boundary.parent / "policy.rs").read_text()
    same = policy[policy.index("pub fn same_bytes("):policy.index("pub open spec fn approved(")]
    code = work / "comparison.rs"
    code.write_text("pub mod policy { use vstd::prelude::*; verus! {\n" + same + "} }\n")

    hist = folder / "flight_history.rs"
    old_hist = old_root.with_name(hist.name).read_text()
    begin = old_hist.index("        let ghost snapshot=self.public_records@;")
    end = old_hist.index("        self.public_records.push(entry);", begin) + len("        self.public_records.push(entry);")
    hook = old_hist[begin:end]
    for p in (hist, root.with_name("first_read_pool.rs"), root.with_name("flight_sessions.rs")):
        req = "requires game.outputs().len() == 0, game.exchanges().len() == 0,"
        budget.edit(p, req, req + " game.applications().len() == 0,")
    budget.edit(hist, "    driver: Driver,", "    public_records:Vec<PublicRecord>,\n    driver: Driver,")
    budget.edit(hist, "&&& self.driver.valid()", "&&& self.driver.valid()\n        &&& consistent(self.public_records@,self.applications())\n        &&& charged(self.driver,self.applications())")
    budget.edit(hist, "Self { driver: Driver::new(", "Self { public_records:Vec::new(), driver: Driver::new(")
    budget.edit(hist, "        let output = self.game.apply(call, input);", "        let ghost prior=self.applications();\n" + hook)
    anchor = "        Some(AppResult { call, output })"
    budget.edit(hist, anchor, "        proof {charge_submission(old(self).driver,self.driver,old(self).applications(),call,input,output);}\n" + anchor)
    budget.append(hist, public.ARTICLE.read_text())
    budget.append(hist, budget.BUDGET.read_text())
    budget.append(hist, """verus! {
impl<G:HandshakeOracle,P:PublicProjection> FlightHistory<G,P> {
    pub proof fn origin_slots(&self,id:usize)
        requires self.valid(),
        ensures typed(self.applications()),
            forall|ch:Input| #[trigger] on_port(self.applications(),ch,Some(id))<=1,
    {self.application_budget(id);}
}
}""")

    for path, child, mod in [(folder / "first_read_pool.rs", "history", "flight_stream::flight_history"),
                             (folder / "flight_sessions.rs", "readers", "flight_stream::flight_history"),
                             (root, "sessions", "first::flight_history")]:
        # Use the exact original public accessor, including its runtime body.
        src = old_root.with_name(path.name).read_text()
        pos = src.index("    pub fn observed_origin(&self,i:usize)")
        begin, end = src.rindex("verus! {", 0, pos), src.index("\n}\n}\n", pos)+5
        outer = src[begin:end]
        method = f"""
    pub proof fn origin_slots(&self,id:usize)
        requires self.valid(),
        ensures {mod}::typed(self.applications()),
            forall|ch:{mod}::query_driver::Input| #[trigger] {mod}::on_port(self.applications(),ch,Some(id))<=1,
    {{ self.{child}.origin_slots(id); }}
"""
        budget.append(path, outer[:outer.index("    pub fn observed_origin(")] + method + outer[outer.index("    pub fn observed_origin("):])
    budget.append(root, ARTICLE.read_text())
    return root, code


def verify(work, verus):
    reports = parent_reports(verus)
    root, comparison = stage(work, reports)
    flags = [verus,"--crate-type","lib","--triggers-mode","silent","--num-threads","4","--out-dir",work]
    export = work / "comparison.vir"
    bound = strict([*flags, "--no-cheating","--compile","--export",export,"--crate-name","confined_boundary",comparison],work)
    flags += ["--crate-name","application_scheduler","--import",f"confined_boundary={export}",
              "--extern",f"confined_boundary={work}/libconfined_boundary.rlib"]
    count = strict([*flags,"--no-cheating",root],work)
    erased = work / "erased"
    erased.mkdir()
    lookup = ["-L",f"dependency={verus.parent}","-L",f"dependency={erased}"]
    rust_lib = ["rustc","--edition=2021","--crate-type","rlib","--out-dir",erased,
                *lookup,"--extern",f"vstd={verus.parent}/libvstd.rlib"]
    capture([*rust_lib,"--crate-name","confined_boundary",comparison],work)
    capture([*rust_lib,"--crate-name","application_scheduler","--extern",
             f"confined_boundary={erased}/libconfined_boundary.rlib",root],work)
    capture(["rustc","--edition=2021",*lookup,"--extern",f"application_scheduler={erased}/libapplication_scheduler.rlib",
             "-o",work/"vectors",VECTORS],work)
    executions = capture([work/"vectors"],work)[1].splitlines()
    if executions != ["same-context request collision from attempts 0 and 1; response unique, missing, and refusal"]:
        raise ValueError("unexpected executable behavior: " + str(executions))
    text = root.read_text()
    failures = {}
    for name,(function,old,new) in CONTROLS.items():
        if text.count(old)!=1:
            raise ValueError("missing mutation site: " + name)
        root.write_text(text.replace(old,new))
        try:
            rc,log = capture([*flags,"--verify-root","--verify-function",
                              ("Scheduler::" if function in ("legal_receive_origin","classified_origin") else "")+function,root],work,ok=False)
        finally:
            root.write_text(text)
        failure = re.search(r"^error: (assertion failed|precondition not satisfied|postcondition not satisfied)$",log,re.M)
        if (not rc or not failure or not re.search(r"application_scheduler\.rs:\d+:\d+",log)
                or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",log)
                or re.search(r"timeout|timed? out|resource limit|rlimit|error\[E",log,re.I)):
            raise ValueError(name+" did not fail semantically\n"+log)
        failures[name]={"method":function,"diagnostic":failure[1]}
    inputs = [Path(__file__).resolve(),ARTICLE,VECTORS,HERE/"application_scheduler_vectors.rs",
              budget.BUDGET,public.ARTICLE,identity.PROOF,Path(public.__file__),Path(budget.__file__),Path(identity.__file__),
              ROOT/"tee/boundary/src/policy.rs",*(HERE/n for n in PARENTS)]
    return {"strict_combined_scheduler":count,"strict_byte_comparison":bound,
            "executable_vectors":executions,"semantic_controls":failures,"predecessors_sha256":PARENTS,
            "tools_sha256":reports["public_origin_evidence.json"]["tools_sha256"],
            "inputs_sha256":{str(p.relative_to(ROOT)):sha(p) for p in inputs},
            "compiled_scheduler":{p.name:sha(p) for p in sorted(root.parent.glob("*.rs"))},
            "compiled_comparison_sha256":sha(comparison)}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS",ROOT/".tools/verus/verus-x86-linux/verus"))
    parser.add_argument("--output",type=Path)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        report=verify(Path(tmp),args.verus.resolve())
    rendered=json.dumps(report,sort_keys=True,indent=2)+"\n"
    if args.output: args.output.write_text(rendered)
    else: print(rendered,end="")
