"""Replay robust header calibration and the causal application charge."""
import argparse
import json
import os
from pathlib import Path
import shutil
import tempfile

import check_header_public_groups as prior

parent = prior.parent
HERE, ROOT = prior.HERE, prior.ROOT
ARTICLE = HERE / "header_robust_calibration.rs"
VECTORS = HERE / "header_robust_calibration_vectors.rs"
OVERLAP = HERE / "header_overlap.rs"
OVERLAP_RECEIPT = HERE / "header_overlap_evidence.json"
RECEIPT = HERE / "header_public_groups_evidence.json"
PINS = {
    RECEIPT: "f1aed64b3baad5db749d3d13bd99d98a263675f79c066286fdb3995a3f3daa17",
    OVERLAP_RECEIPT: "786a693cc6e003fe82353e58fd4d3be3a1cfa96a0528f6e2d913b559f8e06706",
}


def stage(work):
    entry = prior.stage(work)
    shutil.copyfile(OVERLAP, entry.with_name(OVERLAP.name))
    target = entry.with_name(ARTICLE.name)
    shutil.copyfile(ARTICLE, target)
    text = entry.read_text()
    ending = "\n}\n}\n"
    if not text.endswith(ending):
        raise ValueError("changed public_groups module ending")
    entry.write_text(text[:-len(ending)] + '\n}\ninclude!("header_robust_calibration.rs");\n}\npub mod header_overlap;\n')
    # Replay the predecessor statement with an explicit evaluation of its
    # singleton fair law; the additional formulas change Z3's instantiations.
    causal = entry.with_name("causal_round_loss.rs")
    source = causal.read_text()
    original = "assert(p+Seq::empty() =~= p); reveal_with_fuel(expectation,2);"
    strengthened = """assert(p+Seq::empty() =~= p);
            let unit=Seq::<bool>::empty();let rows=fair(w);let g=|b:Tape|f(p+b);
            assert(rows==seq![(unit,1nat)]);
            assert(rows.drop_last().len()==0 && rows.last()==(unit,1nat));
            assert(expectation(rows.drop_last(),g)==0);
            assert(expectation(rows,g)==expectation(rows.drop_last(),g)+rows.last().1*g(rows.last().0));
            assert(rows.last().1*g(rows.last().0)==g(unit)) by(nonlinear_arith)
                requires rows.last().1==1, g(rows.last().0)==g(unit);
            assert(single(p)==expectation(rows,g));"""
    if source.count(original) != 1:
        raise ValueError("changed singleton expectation proof site")
    causal.write_text(source.replace(original, strengthened))
    return entry, target


CONTROLS = (
    ("law_tests", "ignore_histogram_disagreement",
     "if f>r {f}else{r}", "0nat"),
    ("uniform", "swap_one_test_denominator",
     "let e=discrepancy(a,r);let x=weight_if(xs,pass);let y=weight_if(ys,pass);\n        &&& x*R",
     "let e=discrepancy(a,r);let x=weight_if(xs,pass);let y=weight_if(ys,pass);\n        &&& x*A"),
    ("offer_gap", "replace_weighted_rate_by_row_count",
     "score(a,b)*R<=score(r,b)*A+e", "score(a,b)*a.len()<=score(r,b)*r.len()+e"),
    ("cap_from_scores", "subtract_the_sampling_allowance",
     "actual_total*((reference_total-s) as nat)+e", "(actual_total*((reference_total-s) as nat)-e) as nat"),
    ("cap_from_scores", "charge_no_unseen_reference",
     "if reference_total==0 {actual_total} else", "if reference_total==0 {0} else"),
    ("actual_action", "certify_the_reference_against_itself",
     "distance(self.real_law(rows,g),public_chunks(o.profile))<=error(g)",
     "distance(public_chunks(o.profile),public_chunks(o.profile))<=error(g)"),
    ("covered_groups", "give_credit_for_an_unproved_lower_count",
     "crate::header_overlap::covered(self.real_law(rows,g),known(g))", "true"),
    ("covered_groups", "substitute_the_number_of_checked_rows_for_actual_total",
     "totals(g)==weight(self.pool(rows,g))", "totals(g)==known(g).len()"),
    ("covered_groups", "charge_only_half_the_uncovered_weight",
     "(a*dist::weight(r)-dist::weight(crate::header_overlap::certificate(ks,r,a,ks))) as nat",
     "((a*dist::weight(r)-dist::weight(crate::header_overlap::certificate(ks,r,a,ks))) as nat)/2"),
    ("robust_group", "discard_other_public_events",
     "+expectation(rows,|x:Hidden<Z>|self.other_public(x,g)),", "+0nat,"),
    ("robust_group", "discard_addressed_private_replies",
     "Difference::Private=>expectation(rows,|x:Hidden<Z>|self.private_event(x,g)),", "Difference::Private=>0,"),
    ("robust_keys", "drop_unlisted_public_keys",
     "self.total_upper(rows,keys,d,error)+self.fallback(rows,keys,d)",
     "self.total_upper(rows,keys,d,error)"),
    ("robust_application", "drop_prior_round_multiplicity",
     "let budget=self.budget();let rows=self.history(setup);\n            let upper=weight(fair(w))*a.total(budget,setup,k)",
     "let budget=self.budget();let rows=self.history(setup);\n            let upper=a.total(budget,setup,k)"),
)


def verify(work, verus, rustc):
    tools = {}
    for pin, digest in PINS.items():
        if parent.sha(pin) != digest:
            raise ValueError("changed proof receipt: " + pin.name)
        receipt = json.loads(pin.read_bytes())
        for field in ("inputs_sha256", "parents_sha256"):
            for name, expected in receipt[field].items():
                if parent.sha(ROOT / name) != expected:
                    raise ValueError("changed pinned prerequisite: " + name)
        for name, expected in receipt["tools_sha256"].items():
            if parent.sha(verus.parent / name) != expected:
                raise ValueError("changed verifier tool: " + name)
            tools[name] = expected
    flags = [verus, "--crate-type", "lib", "--num-threads", "1", "--triggers-mode", "silent", "--out-dir", work]
    boundary = parent.strict([*flags, "--no-cheating", "--compile", "--export", work / "boundary.vir",
                              "--crate-name", "confined_boundary", parent.BOUNDARY], work)
    entry, target = stage(work)
    flags += ["--crate-name", "header_robust_calibration", "--import", f"confined_boundary={work}/boundary.vir",
              "--extern", f"confined_boundary={work}/libconfined_boundary.rlib"]
    count = parent.strict([*flags, "--no-cheating", "--compile", entry], work)
    with tempfile.TemporaryDirectory(prefix="zdr-robust-exec-", dir=os.environ.get("ZDR_EXEC_TMP", "/tmp")) as tmp:
        binary = Path(tmp) / "vectors"
        parent.capture([rustc, "--edition=2021", "-C", "opt-level=s", "-C", "strip=symbols",
                        "-L", f"dependency={work}", "-L", f"dependency={verus.parent}",
                        "--extern", f"header_robust_calibration={work}/libheader_robust_calibration.rlib",
                        VECTORS, "-o", binary], work)
        result = parent.capture([binary], work)[1].strip()
    expected = ("9 reference vs 16 actual tickets, excess 26, 231 suffixes and wait checked; "
                "partial overlap 108/144, allowance 36; 10 header misses, public 15 (cap 16), private 5, stopped 8 of 28")
    if result != expected:
        raise ValueError("unexpected weighted fixture result: " + result)
    controls = {}
    for fn, name, original, changed in CONTROLS:
        args = [*flags, "--verify-only-module", "public_groups::robust", "--verify-function", "*" + fn]
        diag = prior.previous.header.rejection(work, entry, target, args, original, changed)
        controls[name] = {"function": fn, "diagnostic": diag}
    sources = (ARTICLE, VECTORS, Path(__file__).resolve(), prior.ARTICLE, Path(prior.__file__), OVERLAP, HERE / "causal_round_loss.rs",
               ROOT / "tee/boundary/src/receipt_public_law.rs", ROOT / "tee/boundary/src/finite_oracle.rs")
    return {"strict_boundary": boundary, "strict_joined_article": count, "semantic_controls": controls,
            "weighted_ordinary_frame_vector": result, "tools_sha256": tools,
            "rustc": parent.capture([rustc, "--version"], work)[1].strip(),
            "parents_sha256": {str(p.relative_to(ROOT)): d for p,d in PINS.items()},
            "inputs_sha256": {str(p.relative_to(ROOT)): parent.sha(p) for p in sources}}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS"))
    args = cli.parse_args()
    rustc = shutil.which("rustc")
    if not args.verus or not rustc:
        cli.error("source scripts/env.sh or provide --verus and rustc")
    with tempfile.TemporaryDirectory(prefix="zdr-robust-header-") as temp:
        result = verify(Path(temp), args.verus.resolve(), rustc)
    print(json.dumps(result, sort_keys=True, indent=2))
