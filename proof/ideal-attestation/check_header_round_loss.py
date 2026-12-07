#!/usr/bin/env python3
"""Join the fair round law to the public positive header-transfer profile."""
import argparse
import json
import os
from pathlib import Path
import shutil
import tempfile

import check_causal_round_loss as rounds
import check_header_deadline_mass as header

parent = rounds.parent
ROOT, HERE = parent.ROOT, parent.HERE
ARTICLE = HERE / "header_round_loss.rs"
VECTORS = HERE / "header_round_loss_vectors.rs"
SOURCES = (rounds.ARTICLE, parent.MAIN, parent.TREE, *parent.SUPPORT, header.parent.CODEC, header.parent.LAW)

def stage(work):
    for src in (ARTICLE, *SOURCES):
        dst = work / src.relative_to(ROOT)
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, dst)
    dst = work / header.parent.FRAME.relative_to(ROOT)
    dst.parent.mkdir(parents=True, exist_ok=True)
    dst.write_text("\n".join(p.read_text() for p in (header.parent.FRAME,header.parent.EXTENSION,header.MASS)))
    shutil.copyfile(header.PROFILE, dst.with_name(header.PROFILE.name))
    return work / ARTICLE.relative_to(ROOT)


PINS = {
    HERE / "causal_round_loss_evidence.json": "8b93ac659a2e47086f1ee4ee06d49e99a05a98a6bccfe6a2e61938ca5da967b2",
    HERE / "header_deadline_mass_evidence.json": "c5c8e08bf70b90b29f4f8b2d367091eb236b99c34b4687326ec396f354ea761f",
}

# Keep all mutations well typed; a proof diagnostic at the mutated article is required.
CONTROLS = (
    ("commit", "refuse_all_profiles", "let bins=match header::prepare(cap,prefix,profile)",
     "if cap<=ordinary::RESPONSE_BODY as u32 { return None; }\n    let bins=match header::prepare(cap,prefix,profile)"),
    ("acknowledged", "lose_public_address", "Acknowledged{owner:offer.owner,source:x,peer:y}",
     "Acknowledged{owner:(0,0),source:x,peer:y}"),
    ("acknowledged", "drop_source_progress", "header::accept_with_limit(w,n,cap)",
     "header::accept_with_limit(w,n-1,cap)"),
    ("observed", "read_a_different_continuation", "self.prefix+block).tape[self.round as int]",
     "self.prefix+Seq::<bool>::empty()).tape[self.round as int]"),
    ("selected_count", "inflate_fair_row_weight", "prior.push((row.source,w))", "prior.push((row.source,w+1))"),
    ("decompose", "ignore_other_public_transfer", "None=>if x.public!=y.public {1}else{0}", "None=>0"),
    ("decompose", "ignore_matching_header_feedback", "&& x.public.feedback!=y.public.feedback {1}else{0}",
     "&& false {1}else{0}"),
    ("decompose", "double_count_private_replies", "if x.public==y.public && x.private!=y.private {1nat} else {0nat}",
     "if x.private!=y.private {1nat} else {0nat}"),
    ("profile_budget", "omit_residual_mass", "==header::total(o.profile)+self.other_public(pick,o)",
     "==header::total(o.profile)"),
    ("reached_second", "stop_before_second_command", "if h.len()<2", "if h.len()<1"),
)


def prerequisites(verus):
    tools = {}
    for path, expected in PINS.items():
        if parent.sha(path) != expected:
            raise ValueError(f"changed prerequisite receipt: {path.name}")
        receipt = json.loads(path.read_bytes())
        for field in ("inputs_sha256", "parents_sha256"):
            for name, digest in receipt[field].items():
                if parent.sha(ROOT / name) != digest:
                    raise ValueError(f"changed prerequisite: {name}")
        for name, digest in receipt["tools_sha256"].items():
            if parent.sha(verus.parent / name) != digest:
                raise ValueError(f"changed verifier tool: {name}")
            tools[name] = digest
    return tools


def verify(work, verus, rustc):
    tools = prerequisites(verus)
    flags = [verus, "--crate-type", "lib", "--num-threads", "1", "--triggers-mode", "silent", "--out-dir", work]
    boundary = parent.strict([*flags, "--no-cheating", "--compile", "--export", work / "boundary.vir",
                              "--crate-name", "confined_boundary", parent.BOUNDARY], work)
    staged = stage(work)
    flags += ["--crate-name", "header_round_loss", "--import", f"confined_boundary={work}/boundary.vir",
              "--extern", f"confined_boundary={work}/libconfined_boundary.rlib"]
    checked = parent.strict([*flags, "--no-cheating", "--compile", staged], work)
    # The verifier workspace may be on a noexec tmpfs. Only the stripped fixture
    # binary needs an executable filesystem.
    with tempfile.TemporaryDirectory(dir=os.environ.get("ZDR_EXEC_TMP", "/tmp"), prefix="zdr-header-round-exec-") as tmp:
        binary = Path(tmp) / "vectors"
        parent.capture([rustc, "--edition=2021", "-C", "opt-level=s", "-C", "strip=symbols",
                        "-L", f"dependency={work}", "-L", f"dependency={verus.parent}",
                        "--extern", f"header_round_loss={work}/libheader_round_loss.rlib", VECTORS, "-o", binary], work)
        result = parent.capture([binary], work)[1].strip()
    expected = ("8 continuation blocks after matching first write: 2 header misses + 2 residual = 4 "
                "public first differences; 2 private first differences")
    if result != expected:
        raise ValueError(f"unexpected continuation counts: {result}")
    rejected = {}
    for function, name, before, after in CONTROLS:
        args = [*flags, "--verify-only-module", "header_round", "--verify-function", "*" + function]
        diagnostic = header.rejection(work, staged, staged, args, before, after)
        rejected[name] = {"function": function, "diagnostic": diagnostic}
    files = (Path(__file__).resolve(), ARTICLE, VECTORS, *SOURCES, header.parent.FRAME,
             header.parent.EXTENSION, header.MASS, header.PROFILE, Path(rounds.__file__),
             Path(header.__file__), Path(parent.__file__), header.parent.PACKETS / "check_scheduled_external.py")
    return {"strict_boundary": boundary, "strict_joined_article": checked, "ordinary_frame_vector": result,
            "rustc": parent.capture([rustc, "--version"], work)[1].strip(),
            "semantic_controls": rejected, "tools_sha256": tools,
            "inputs_sha256": {str(p.relative_to(ROOT)): parent.sha(p) for p in files},
            "parents_sha256": {str(p.relative_to(ROOT)): h for p,h in PINS.items()}}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS"))
    args = cli.parse_args()
    rustc = shutil.which("rustc")
    if not args.verus or not rustc:
        cli.error("source scripts/env.sh or provide --verus and rustc")
    with tempfile.TemporaryDirectory(prefix="zdr-header-round-") as temp:
        report = verify(Path(temp), args.verus.resolve(), rustc)
    print(json.dumps(report, sort_keys=True, indent=2))
