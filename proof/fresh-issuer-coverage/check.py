#!/usr/bin/env python3
"""Check the mixed prechallenge/online restricted issuer coverage theorem."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
BASE = Path("proof/ideal-attestation")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def between(text, start, stop):
    if text.count(start) != 1 or text.count(stop) != 1:
        raise ValueError(f"ambiguous source interval for {start}")
    return text[text.index(start):text.index(stop)]


def stage(root, work):
    def read(name):
        return (root / BASE / name).read_text()
    pc = read("public_context_bootstrap.rs")
    auditor = read("issuer_offer_origin.rs")
    packets = read("packet_environment.rs")
    data = between(read("joint_environment.rs"), "pub type Bytes =", "pub type Address =")
    byte_projection = between(packets, "pub open spec fn bytes(v:", "pub trait PacketPort {")
    module = "\n".join([
        "use vstd::prelude::*; use confined_boundary::{offer,preimage,attestation_document as doc,",
        "attestation_parser as cose,nitro_client::{Authority,Initiator},client,signed_origin as origin,",
        "receipt_gate::Epoch};",
        "pub mod pe {use vstd::prelude::*; verus!{", data, byte_projection, "} }",
        "use pe::Bytes; verus! {",
        between(pc, "#[derive(Copy,Clone)]\npub struct Claim", "// Erased bookkeeping."),
        between(auditor, "pub struct Note {", "pub open spec fn archive("),
        between(auditor, "pub open spec fn authenticated_note<", "fn returned(s:"),
        (HERE / "issuer.rs").read_text(), "}"])
    (work / "issuer.rs").write_text(module)
    shutil.copyfile(root / BASE / "setup.rs", work / "setup.rs")
    for name in ("coverage.rs","mass.rs","book.rs"):
        shutil.copyfile(HERE/name,work/name)
    binding = "pub mod setup; pub mod issuer; pub mod coverage; pub mod book; pub mod mass;\n"
    (work/"lib.rs").write_text(binding)


def run(args, work):
    p = subprocess.run(args, cwd=work, capture_output=True, text=True, timeout=900,
                       env=os.environ | {"RUST_MIN_STACK":"67108864"})
    return p.returncode, p.stdout + p.stderr


def command(verus,exports):
    return [str(verus),"--crate-type=lib","--no-cheating","--num-threads","1","--triggers-mode","silent",
            "--crate-name","fresh_issuer","--import",f"confined_boundary={exports}/boundary.vir",
            "--extern",f"confined_boundary={exports}/libconfined_boundary.rlib","-L",f"dependency={exports}"]

PARENTS = {
    str(BASE/"evidence.json"): "6954e0aba11dcde38bfb4c03134a2e840ac5b903e371bd17af59a36e42833fdb",
    str(BASE/"histories-evidence.json"): "6e43777f5392a22f3f7fed528d3eed9c9b2864e08be0e8c8ad27e97fde15d823",
    str(BASE/"issuer_offer_origin_evidence.json"): "8ab8ed53bc9f5cc85c3c293b156f00f5c4b37141d3d4672d77b71b74098271e9",
}
# The positive article always verifies the complete joined crate. Mutants run
# at their claimed theorem, and only a located proof failure qualifies.
CONTROLS = [
    ("accept_unrelated_signed_input","coverage","checked_signed_input","&& origin::tbs(n.payload)==raw.input",""),
    ("accept_another_measured_epoch","coverage","bound_witness","&& gate::owner(r.issue.epoch(),t.nonce,a),",","),
    ("allow_return_after_public_test","coverage","bound_witness"," && prefix(rs[j].after,end)",""),
    ("allow_return_before_draw","coverage","bound_witness","prefix(draw,(#[trigger] rs[j]).before) && prefix(rs[j].after,end)","prefix((#[trigger] rs[j]).after,end)"),
    ("forget_signed_log","coverage","accepted_origin","&&& x.test.archive.signs==signs(h)",""),
    ("forget_archive_at_actual_approval","book","approve","let ghost h=self.before()+self.entries().map","let ghost h=self.entries().map"),
    ("count_failed_attempt_as_completed","book","ask","else {final(self).entries()==old(self).entries()}","else {final(self).entries().len()==old(self).entries().len()+1}"),
    ("overlap_archive_and_error","mass","row_identity","if !archive(p,x) && setup::exception","if setup::exception"),
    ("overlap_archive_and_online","mass","row_identity","if !archive(p,x) && !setup::exception","if !setup::exception"),
    ("one_archived_challenge_per_history","mass","partition","let a=g.before.len()*g.atom_cap","let a=g.atom_cap"),
    ("round_coverage_down","mass","ticket_threshold","1+((n-1) as nat)/unit","n/unit"),
    ("swap_external_population_unit","mass","necessary_fresh_mass","let y=history_sum(gs,|g:Group|passed(g))*r","let y=history_sum(gs,|g:Group|passed(g))*i"),
]


def verified(args, work):
    status, log = run(args, work)
    match = re.search(r"^verification results:: (\d+) verified, 0 errors\s*$", log, re.M)
    if status or not match or "partial verification" in log or "warning:" in log:
        raise ValueError(log[-7000:])
    return int(match[1])


def negative(flags, work, case):
    name, module, function, old, new = case
    path = work/(module+".rs")
    source = path.read_text()
    if source.count(old) != 1:
        raise ValueError("ambiguous semantic control "+name)
    modified = source.replace(old,new)
    path.write_text(modified)
    try:
        target_flags=[f for f in flags if f!="--no-cheating"]
        status, log = run([*target_flags, "--verify-only-module",module,"--verify-function","*"+function,work/"lib.rs"],work)
    finally:
        path.write_text(source)
    begin = re.search(r"\bfn "+function+r"\b", modified).start()
    next_fn = re.search(r"\n\s*(?:pub\s+)?(?:proof\s+|open\s+spec\s+|closed\s+spec\s+)?fn\s+",modified[begin+1:])
    first = modified.count("\n",0,begin)+1
    last = modified.count("\n",0,begin+next_fn.start()+1)+1 if next_fn else len(modified.splitlines())
    locations = [int(n) for n in re.findall(module+r"\.rs:(\d+):",log)]
    if (status==0 or not re.search(r"^error: (assertion failed|precondition not satisfied|postcondition not satisfied|requires not satisfied)",log,re.M)
            or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",log)
            or not any(first<=n<=last for n in locations)
            or re.search(r"error\[E|timed? ?out|rlimit|resource limit|internal error",log,re.I)):
        raise ValueError(f"control {name} did not fail in {module}::{function}\n{log[-3500:]}")
    return module+"::"+function


def article(root,work,exports,verus):
    stage(root,work)
    flags=command(verus,exports)
    count=verified([*flags,"--compile","--out-dir",work,work/"lib.rs"],work)
    controls={case[0]:negative(flags,work,case) for case in CONTROLS}
    repeat=verified([*flags,work/"lib.rs"],work)
    if repeat!=count:
        raise ValueError("positive replays differ")
    return count,controls


def portable(root,work,verus):
    import examples
    for path, pin in PARENTS.items():
        if digest(root/path)!=pin:
            raise ValueError("parent receipt changed: "+path)
    tools={n:digest(verus.parent/n) for n in ("verus","rust_verify","vstd.vir","z3")}
    old=json.loads((root/BASE/"histories-evidence.json").read_text())
    if old["tools_sha256"]!=tools or old["fixed_history_receipt_sha256"]!=PARENTS[str(BASE/"evidence.json")]:
        raise ValueError("unexpected verifier or approval history parent")
    # Link the joined definitions, not just the parent receipt names.
    fixed=json.loads((root/BASE/"evidence.json").read_text())
    origin=json.loads((root/BASE/"issuer_offer_origin_evidence.json").read_text())
    bootstrap_path=str(BASE/"public_context_bootstrap_evidence.json")
    if digest(root/bootstrap_path)!=origin["parents_sha256"][bootstrap_path]:
        raise ValueError("changed public issuer parent")
    bootstrap=json.loads((root/bootstrap_path).read_text())
    proof_inputs={
        **{name:value for name,value in fixed["repository_inputs"].items()
           if name.startswith("tee/boundary/src/") or name==str(BASE/"setup.rs")},
        str(BASE/"issuer_offer_origin.rs"):origin["inputs_sha256"][str(BASE/"issuer_offer_origin.rs")],
        **{str(BASE/n):bootstrap["inputs_sha256"][str(BASE/n)] for n in ("packet_environment.rs","public_context_bootstrap.rs")},
    }
    for name,value in proof_inputs.items():
        if digest(root/name)!=value:
            raise ValueError("input differs from its prior proof: "+name)
    src=root/"tee/boundary/src"
    flags=[verus,"--crate-type=lib","--crate-name","confined_boundary","--triggers-mode","silent",
           "--num-threads","1","--no-cheating","--compile","--export",work/"boundary.vir","--out-dir",work]
    boundary=verified([*flags,src/"lib.rs"],work)
    count,controls=article(root,work,work,verus)
    index={str(p.relative_to(root)):digest(p) for p in sorted(src.rglob("*.rs"))}
    owned=["issuer.rs","book.rs","coverage.rs","mass.rs","check.py","examples.py"]
    inputs={f"proof/fresh-issuer-coverage/{n}":digest(HERE/n) for n in owned}
    parentsources=("setup.rs","public_context_bootstrap.rs","issuer_offer_origin.rs","joint_environment.rs","packet_environment.rs")
    inputs.update({str(BASE/n):digest(root/BASE/n) for n in parentsources})
    return {
        "schema":"fresh-issuer-coverage-v1","parents_sha256":PARENTS,"inputs_sha256":inputs,
        "production_boundary_tree_sha256":hashlib.sha256(json.dumps(index,sort_keys=True,separators=(",",":")).encode()).hexdigest(),
        "production_boundary_rs_files":len(index),"tools_sha256":tools,"strict_boundary":boundary,
        "strict_join":count,"positive_replays":2,"semantic_controls":controls,"arithmetic":examples.checks(),
        "scope":{"client":"setup::test_offer -> client::approve","observable":"public approval bit",
                 "entries":["book::Frozen::after_draw","book::Session::ask","book::Session::approve","coverage::bound_witness","coverage::accepted_origin","mass::partition","mass::ticket_threshold","mass::necessary_fresh_mass","mass::reference_target"],
                 "archive_cap":"sum_h min(weight_h, archive_length_h * conditional_atom_ticket_cap_h)",
                 "exception":"accepted production monitor exception outside an archive hit",
                 "fresh":"accepted, off archive and exception, with an authenticated post-draw pre-test returned signed input and owning measured epoch",
                 "unit":"ideal tickets; R and I are independent population totals; epsilon is an approval probability difference",
                 "minimum":"max(0, ceil(I * (a/R - epsilon) - archive - exception))",
                 "measured_issuer_granted":False,"production_probability":False,"ideal_semantics_changed":False},
    }


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root",type=Path,default=HERE.parents[1],help="repository root containing the frozen parents and boundary")
    parser.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS"),required=not os.environ.get("ZDR_VERUS"))
    args=parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="fresh-issuer-") as tmp:
        receipt=portable(args.root.resolve(),Path(tmp),args.verus.resolve())
    print(json.dumps(receipt,indent=2,sort_keys=True))


if __name__=="__main__":
    main()
