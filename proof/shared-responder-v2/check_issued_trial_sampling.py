"""Replay the stopped issued game with both exterior trial laws derived from causal samples."""
import argparse
import json
from pathlib import Path
import re
import shutil
import tempfile

import check_stopped_response_game as parent

HERE = parent.HERE
ROOT = HERE.parents[1]
MODULE = "issued_trial_sampling"
GAME = HERE / "stopped-response-game-evidence.json"
GAME_SHA = "f0574883e9abb57e934352e71bab7a21e52a5495099187c6eb3722bfe4846e04"
SAMPLER = ROOT / "proof/ideal-attestation/causal_trial_sampling_evidence.json"
SAMPLER_SHA = "26848d51a685e8a13306a1c878795661906e3b75a12cd6350be4414a68e7dfd7"
sha = parent.game.sha


def controls(verifier, flags, entry, staged, build):
    mutations = (
        ("change_initialized_game_draw", "initialized_trials", "draw:base.draw,",
         "draw:|e:E,i:int,raw:Tape|(base.draw)(e,i,raw.push(false)),"),
        ("use_fresh_bits_beyond_the_agreed_prefix", "online_columns",
         "l.tape.take(k as int)==sampling::coupled(source,g,obs,left_mask,h,e,more).tape.take(k as int)",
         "l.tape==sampling::coupled(source,g,obs,left_mask,h,e,more).tape"),
    )
    original = staged.read_text()
    for label, method, before, after in mutations:
        if original.count(before) != 1:
            raise ValueError("different semantic control site " + label)
        try:
            staged.write_text(original.replace(before, after))
            status, log = verifier.checked([*flags, "--verify-only-module", MODULE,
                                            "--verify-function", method, entry], build)
        finally:
            staged.write_text(original)
        if (status != 1 or str(staged) + ":" not in log
                or not re.search(r"error: (assertion failed|postcondition not satisfied)", log)
                or not re.search(r"verification results:: 0 verified, 1 errors?\b", log)
                or re.search(r"resource limit|timed out|internal error|error\[E", log, re.I)):
            raise ValueError(label + "\n" + log)
    return [m[0] for m in mutations]


def qualify(work, applications, journals):
    route = parent.apps.handoff.route
    archive = route.receipt(GAME, GAME_SHA)
    route.receipt(SAMPLER, SAMPLER_SHA)
    verus = route.qualified_tools(archive)
    if journals is not None and applications is None:
        raise ValueError("journal exports require matching application exports")
    inputs = (Path(__file__).resolve(), HERE / (MODULE + ".rs"))
    pins = {p.name: sha(p) for p in inputs}
    if parent.replay(work, applications, journals) != archive:
        raise ValueError("different stopped issued game")
    if journals is None:
        journals = work / "journals"
    if applications is None:
        applications = journals / "applications/exports"
    applications = applications.resolve(strict=True)
    journals = journals.resolve(strict=True)
    application = route.receipt(parent.stopped.APPLICATIONS, parent.stopped.APPLICATIONS_SHA)
    deps = parent.calibration.application_imports(application["dependency_closure"])
    build = work / "issued"
    entry = build / "proof/shared-responder-v2/interleaved.rs"
    old = 'include!("../ideal-attestation/joint_game.rs");'
    new = 'include!("../ideal-attestation/causal_trial_sampling.rs");'
    text = entry.read_text()
    if text.count(old) != 1:
        raise ValueError("different root game include")
    entry.write_text(text.replace(old, new) + f"\n#[cfg(verus_keep_ghost)] pub mod {MODULE};\n")
    staged = entry.with_name(MODULE + ".rs")
    shutil.copyfile(inputs[1], staged)
    compiler = parent.calibration.handoff.identity.tools.returned.parent.tools
    flags = compiler.verify_flags(verus, applications, MODULE, deps)
    flags[flags.index("--num-threads") + 1] = "1"
    flags[flags.index("--out-dir") + 1] = build
    journal = parent.calibration.NAME
    flags.extend(["-L", f"dependency={journals}", "--extern", f"{journal}={journals}/lib{journal}.rlib",
                  "--import", f"{journal}={journals}/{journal}.vir"])
    verifier = parent.game.issued.base
    count = verifier.strict([*flags, "--no-cheating", "--compile", entry], build)
    rejected = controls(verifier, flags, entry, staged, build)
    if pins != {p.name: sha(p) for p in inputs}:
        raise ValueError("a sampled game input changed during qualification")
    return {"stopped_issued_game_sha256": GAME_SHA, "causal_sampler_sha256": SAMPLER_SHA,
            "issued_expression_sha256": archive["issued_expression_sha256"], "source_sha256": pins,
            "strict_verified": count, "rejected_changes": rejected}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exports", type=Path, help="qualified immediate writer application compiler exports")
    parser.add_argument("--journal-exports", type=Path, help="matching qualified stopped journal exports")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(qualify(Path(directory), args.exports, args.journal_exports), indent=2, sort_keys=True))
