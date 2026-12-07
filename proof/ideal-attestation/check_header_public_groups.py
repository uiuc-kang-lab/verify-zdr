"""Verify public-key pooling of adaptive round budgets."""
import argparse
import json
import os
from pathlib import Path
import shutil
import tempfile

import check_header_round_loss as previous

parent = previous.parent
ROOT, HERE = previous.ROOT, previous.HERE
ARTICLE = HERE / "header_public_groups.rs"


def stage(work):
    previous.stage(work)
    staged = work / ARTICLE.relative_to(ROOT)
    shutil.copyfile(ARTICLE, staged)
    return staged


RECEIPT = HERE / "header_round_loss_evidence.json"
PIN = "4637fad4663a4032ceb1fc9162a418eecfea84b1017b513bb8bbb12af8c929b4"
VECTORS = HERE / "header_public_groups_vectors.rs"
# Every variant is well typed and must invalidate a named proof obligation.
CONTROLS = (
    ("histogram_test", "compare_only_the_empty_chunk",
     "requires forall|c:Bytes| #[trigger]frequency(xs,c)==#[trigger]frequency(ys,c),",
     "requires frequency(xs,Seq::empty())==frequency(ys,Seq::empty()),"),
    ("public_tallies", "count_rows_instead_of_ticket_weights", "push((r.chunk@,r.tickets as nat))",
     "push((r.chunk@,1nat))"),
    ("remove_atom", "retain_one_copy_of_a_repeated_label", "if xs.last().0==c {prior}else{prior.push(xs.last())}",
     "if xs.last().0==c {xs.drop_last()}else{prior.push(xs.last())}"),
    ("writer_tallies", "erase_the_last_acknowledged_byte", "pushforward(rows,|a:Attempt|header_round::source_chunk(a))",
     "pushforward(rows,|a:Attempt|header_round::source_chunk(a).drop_last())"),
    ("histogram_scores", "replace_histogram_by_total_weight",
     "forall|c:Bytes| #[trigger]frequency(public_chunks(obs),c)==#[trigger]frequency(actual_chunks(rows),c)\n}",
     "weight(public_chunks(obs))==weight(actual_chunks(rows))\n}"),
    ("attach_mass", "drop_hidden_multiplicity", "push((writer,m*w))", "push((writer,w))"),
    ("pool_mass", "mix_other_visible_keys", "if w>0 && self.in_group(x,g) {attach(prior", "if w>0 {attach(prior"),
    ("over_setup", "double_setup_tickets", "tickets(setup,self.round*self.arm.width)",
     "tickets(trial_sampling::copies(setup,2),self.round*self.arm.width)"),
    ("group", "remove_matched_header_feedback", "expectation(rows,|x:Hidden<Z>|self.other_public(x,g)),",
     "0nat,"),
    ("group", "omit_addressed_private_difference", "Difference::Private=>expectation(rows,|x:Hidden<Z>|self.private_event(x,g)),",
     "Difference::Private=>0,"),
    ("all_groups", "count_the_same_public_key_twice", "gs.no_duplicates() && forall|i:int|0<=i<gs.len()",
     "true && forall|i:int|0<=i<gs.len()"),
    ("complete_keys", "charge_stopped_prefixes", "if self.active(x){self.arm.first_hits(x.0,self.round,x.1,d)}else{0}",
     "if self.active(x){self.arm.first_hits(x.0,self.round,x.1,d)}else{1}"),
    ("application_cost", "lose_unspent_randomness", "a.total(budget,setup,k+1)==B*a.total(budget,setup,k)",
     "a.total(budget,setup,k+1)==a.total(budget,setup,k)"),
    ("reached", "erase_a_disclosed_signal", "signal:if z==3 {seq![7u8]}else{Seq::empty()}",
     "signal:Seq::empty()"),
    ("demo_application", "calibrate_a_different_group",
     "histogram(o.profile,l.pool(l.history(setup),public_key(o,0)))",
     "histogram(o.profile,l.pool(l.history(setup),public_key(o,3)))"),
)


def verify(work, verus, rustc):
    if parent.sha(RECEIPT) != PIN:
        raise ValueError("changed header-round receipt")
    prior = json.loads(RECEIPT.read_bytes())
    for field in ("parents_sha256", "inputs_sha256"):
        for path, digest in prior[field].items():
            if parent.sha(ROOT / path) != digest:
                raise ValueError("changed prerequisite: " + path)
    for name, digest in prior["tools_sha256"].items():
        if parent.sha(verus.parent / name) != digest:
            raise ValueError("changed verifier tool: " + name)
    flags = [verus, "--crate-type", "lib", "--num-threads", "1", "--triggers-mode", "silent", "--out-dir", work]
    boundary = parent.strict([*flags, "--no-cheating", "--compile", "--export", work / "boundary.vir",
                              "--crate-name", "confined_boundary", parent.BOUNDARY], work)
    staged = stage(work)
    flags += ["--crate-name", "header_public_groups", "--import", f"confined_boundary={work}/boundary.vir",
              "--extern", f"confined_boundary={work}/libconfined_boundary.rlib"]
    count = parent.strict([*flags, "--no-cheating", "--compile", staged], work)
    with tempfile.TemporaryDirectory(prefix="zdr-public-group-exec-", dir=os.environ.get("ZDR_EXEC_TMP", "/tmp")) as tmp:
        binary = Path(tmp) / "vectors"
        parent.capture([rustc, "--edition=2021", "-C", "opt-level=s", "-C", "strip=symbols",
                        "-L", f"dependency={work}", "-L", f"dependency={verus.parent}",
                        "--extern", f"header_public_groups={work}/libheader_public_groups.rlib", VECTORS, "-o", binary], work)
        observed = parent.capture([binary], work)[1].strip()
    expected = ("4 histogram rows replaced 8 hidden rows; 231 offer scores agree; single pooled offer scored 10/16 on four individually miscalibrated prefixes; "
                "28 full tickets: 9 public, 5 private, 8 stopped")
    if observed != expected:
        raise ValueError("unexpected grouped trace counts: " + observed)
    rejected = {}
    for function, name, old, new in CONTROLS:
        args = [*flags, "--verify-only-module", "public_groups", "--verify-function", "*" + function]
        diag = previous.header.rejection(work, staged, staged, args, old, new)
        rejected[name] = {"function": function, "diagnostic": diag}
    sources = (ARTICLE, VECTORS, Path(__file__).resolve(), Path(previous.__file__), previous.ARTICLE)
    return {"strict_boundary": boundary, "strict_joined_article": count, "semantic_controls": rejected,
            "weighted_ordinary_frame_vector": observed, "tools_sha256": prior["tools_sha256"],
            "rustc": parent.capture([rustc,"--version"],work)[1].strip(),
            "parents_sha256": {str(RECEIPT.relative_to(ROOT)): PIN},
            "inputs_sha256": {str(p.relative_to(ROOT)): parent.sha(p) for p in sources}}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS"))
    args = cli.parse_args()
    rustc = shutil.which("rustc")
    if not args.verus or not rustc:
        cli.error("source scripts/env.sh or supply --verus and rustc")
    with tempfile.TemporaryDirectory(prefix="zdr-public-groups-") as temp:
        result = verify(Path(temp), args.verus.resolve(), rustc)
    print(json.dumps(result, sort_keys=True, indent=2))
