#!/usr/bin/env python3
"""Check the addressed callback comparator in the bounded joint discrepancy experiment."""
import argparse
import json
import os
from pathlib import Path
import shutil
import tempfile

import check_addressed_callback as addressed
import check_causal_round_loss as rounds

HERE, ROOT = addressed.HERE, addressed.ROOT
cp = addressed.cp
sampling = rounds.parent
ARTICLE = HERE / "callback_private_loss.rs"
VECTORS = HERE / "callback_private_loss_vectors.py"
PINS = {
    HERE / "addressed_callback_evidence.json": "88ef57744fbaf09060ef7f1de992324c62353ad6d85a3ca879e347ac40f4cca0",
    HERE / "causal_round_loss_evidence.json": "8b93ac659a2e47086f1ee4ee06d49e99a05a98a6bccfe6a2e61938ca5da967b2",
}
SUPPORT = (rounds.ARTICLE, sampling.MAIN, sampling.TREE, *sampling.SUPPORT)


def prerequisites(v):
    for f, pin in PINS.items():
        d = json.loads(f.read_bytes())
        if sampling.sha(f) != pin:
            raise ValueError(f"changed parent receipt {f.name}")
        for field in ("parents_sha256", "inputs_sha256"):
            for n, h in d[field].items():
                if sampling.sha(ROOT / n) != h:
                    raise ValueError(f"changed parent input {n}")
        for n, h in d["tools_sha256"].items():
            if sampling.sha(v.parent / n) != h:
                raise ValueError(f"changed tool {n}")


def build(w, v):
    prerequisites(v)
    parent = json.loads(next(iter(PINS)).read_bytes())
    b, s, p, l, packet = addressed.stage(w, v)
    for f, n in [(b, "staged_boundary"), (s, "staged_scheduler"), (p, "staged_producer")]:
        if cp.tree(f.parent) != parent[n]:
            raise ValueError(n)
    for f, field in [(packet, "staged_packet_sha256"), (l, "staged_model_sha256")]:
        for n, h in parent[field].items():
            if sampling.sha(f.with_name(n)) != h:
                raise ValueError(n)
    flags = addressed.previous.prev.scheduled.fixed.arguments(v, w)
    counts = {}
    for n, f in [("std", ROOT / "proof/stdlib/src/lib.rs"), ("inference", l)]:
        options = [] if n == "std" else ["--no-cheating", "-C", "opt-level=2"]
        counts[n] = cp.strict([*flags[n], *options, "--compile", "--export", w/(n+".vir"), "--out-dir", w, f], w)
    counts["boundary"] = addressed.previous.prev.paired.boundary(w,v,b)
    counts["scheduler"] = cp.strict([*cp.events.flags(w,v), "--no-cheating", "--compile", "--export", w/"events.vir",s],w)
    counts["joint_environment"] = addressed.previous.prev.paired.real.joint(w,v)
    counts["producer"] = cp.strict([*addressed.previous.prev.paired.real.flags(w,v), "--compile", "--export", w/"producer.vir",p],w)
    counts["public_observer_and_product"] = cp.strict([*flags["packet"], "--no-cheating", "--compile", "--export",w/"packet.vir","--out-dir",w,packet],w)
    if counts != parent["verified"]:
        raise ValueError("addressed callback proof obligation count changed")
    return counts


def stage(w):
    for s in (*SUPPORT, ARTICLE):
        target = w / s.relative_to(ROOT)
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(s, target)
    return w / ARTICLE.relative_to(ROOT)


def flags(w, v):
    args = addressed.previous.prev.scheduled.fixed.arguments(v,w)["packet"]
    args[args.index("--crate-name")+1] = "callback_private_loss"
    return [*args, "--extern", f"public_external={w}/libpublic_external.rlib", "--import", f"public_external={w}/packet.vir"]


def verify(w, v):
    counts = build(w, v)
    return finish(w, v, counts)


# Each edit must reach the relevant obligation and fail there.
CONTROLS = (
    ("missing_example", "encode_missing_as_empty_record",
     "None => Seq::empty(),", "None => seq![PrivateReply{address,reply:Reply::Record(Seq::empty())}],"),
    ("cancel_frame", "erase_selected_reply", "self.before + selected + self.after", "self.before + self.after"),
    ("classify_row", "double_count_public_disagreement", "if x.public!=y.public {None} else", "if false {None} else"),
    ("classify_row", "lose_foreign_private_reply", "x.private!=y.private {Some(Class::OtherPrivate)}", "false {Some(Class::OtherPrivate)}"),
    ("classify_row", "invert_withheld_owner",
     "else if c.left.record().is_none() {Some(Class::LeftWithheld)}",
     "else if c.left.record().is_none() {Some(Class::RightWithheld)}"),
    ("qualified", "allow_incompatible_observed_words",
     "&&& (a.word.is_prefix_of(b.word) || b.word.is_prefix_of(a.word))", "&&& true"),
    ("classify_row", "claim_collision_without_shared_digest",
     "hash(self.right_loaded)==self.digest", "true"),
    ("local_budget", "omit_independent_qualified_disagreement",
     "+self.mass(cases,Class::Collision)+self.mass(cases,Class::DifferentQualified)",
     "+self.mass(cases,Class::Collision)"),
    ("one", "count_after_absorption", "&& self.arm.live(self.z,self.k,self.past)", "&& true"),
    ("availability_row", "allow_unaligned_qualified_inputs",
     "==> c.aligned() && c.left.evidence().weights==c.right.evidence().weights),", "==> c.left.evidence().weights==c.right.evidence().weights),"),
    ("availability_row", "count_simultaneous_withholding",
     "c.left.evidence().missing!=c.right.evidence().missing", "(c.left.evidence().missing||c.right.evidence().missing)"),
    ("from_loads", "allow_different_accepted_digests", "left.digest()==right.digest(),c.digest", "c.digest"),
)


def finish(w,v,counts):
    from callback_private_loss_vectors import vectors, common_inputs
    source = stage(w)
    args = flags(w, v)
    joined = cp.strict([*args, "--no-cheating", source], w)
    rejected = {}
    for func, name, before, after in CONTROLS:
        diag = addressed.previous.prev.scheduled.scheduled.rejection(
            w,source,source,[*args,"--verify-only-module","callback_loss","--verify-function","*"+func],before,after)
        rejected[name] = {"function":func,"diagnostic":diag}
    files = (Path(__file__).resolve(),ARTICLE,VECTORS,Path(addressed.__file__),Path(rounds.__file__),*SUPPORT)
    return {"strict_addressed_prerequisites":counts,"strict_joined_experiment":joined,
            "semantic_controls":rejected,"finite_examples":[vectors(0),vectors(3)],"aligned_timing_example":common_inputs(),
            "tools_sha256":json.loads(next(iter(PINS)).read_bytes())["tools_sha256"],
            "parents_sha256":{str(p.relative_to(ROOT)):h for p,h in PINS.items()},
            "inputs_sha256":{str(p.relative_to(ROOT)):sampling.sha(p) for p in files}}


if __name__ == "__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS"))
    args=cli.parse_args()
    if not args.verus:
        cli.error("source scripts/env.sh or pass --verus")
    with tempfile.TemporaryDirectory(prefix="callback-private-loss-") as work:
        result=verify(Path(work),args.verus.resolve())
    print(json.dumps(result,sort_keys=True,indent=2))
