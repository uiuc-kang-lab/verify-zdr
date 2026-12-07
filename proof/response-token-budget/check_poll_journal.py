"""Check the selected poll calls and their classification in the sampled stopped game."""
import argparse
import json
from pathlib import Path
import re
import shutil
import tempfile

import check_retained as retained
import check_issued_trial_sampling as sampled
import stage_issued_poll_journal as poll

HERE = Path(__file__).resolve().parent
SAMPLING_SHA = "ed719ce7cf2747a0c7edf2048910caaa3fd1e971513ef833d53f211d52207339"
receiver = retained.receiver
sha = retained.registered.sha


def transport(work, cache, record, lower):
    if cache is None:
        graph = work / "transport"
        graph.mkdir()
        measured = retained.continuity.check(graph, None)
        def portable(data):
            return {k: v for k, v in data.items() if k not in retained.COMPILER_FIELDS}
        if portable(measured) != portable(record):
            raise ValueError("different qualified transport source graph")
    else:
        graph = cache.resolve(strict=True)
        manifest = receiver.stopped.previous.manifest
        if (manifest(graph / "applications/exports", lower["dependency_closure"]) != record["application_exports_sha256"]
                or manifest(graph / "journals", [receiver.stopped.previous.NAME]) != record["journal_exports_sha256"]):
            raise ValueError("different response transport or journal exports")
    return graph / "applications/exports", graph / "journals"


def controls(verifier, flags, entry, build):
    source = entry.with_name("issued_poll_journal.rs")
    text = source.read_text()
    original = "tag==game::Category::MatchedEmpty"
    if text.count(original) != 1:
        raise ValueError("different empty-publication control site")
    try:
        source.write_text(text.replace(original, "tag==game::Category::WrongOffer"))
        status, log = verifier.checked([*flags, "--verify-only-module", "concrete_response_round",
                                        "--verify-function", "observe_poll", entry], build)
    finally:
        source.write_text(text)
    if (status != 1 or str(source) + ":" not in log or "error: postcondition not satisfied" not in log
            or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?\b", log)
            or re.search(r"resource limit|timed out|internal error|error\[E", log, re.I)):
        raise ValueError("unexpected result when misclassifying a matched-size empty return\n" + log)
    return ["attribute_a_missing_publication_to_the_size_choice"]


def qualify(work, cache):
    sampled_record = sampled.HERE / "issued-trial-sampling-evidence.json"
    if sha(sampled_record) != SAMPLING_SHA:
        raise ValueError("different sampled game")
    previous = json.loads(sampled_record.read_bytes())
    for name, pin in previous["source_sha256"].items():
        if sha(sampled.HERE / name) != pin:
            raise ValueError("different sampled game input " + name)
    base, profile, lower = receiver.authenticated_inputs()
    receiver.handoff.route.receipt(sampled.SAMPLER, sampled.SAMPLER_SHA)
    if previous["stopped_issued_game_sha256"] != receiver.BASE_SHA:
        raise ValueError("different parent for the sampled issued game")
    verus = receiver.handoff.route.qualified_tools(base)
    record = retained.registered.authenticate(HERE / "continuity-evidence.json", retained.TRANSPORT_RECORD)
    ancestor = retained.registered.authenticate(retained.registered.RECEIVER, retained.registered.RECEIVER_SHA)
    if record["receiver_evidence_sha256"] != retained.registered.RECEIVER_SHA:
        raise ValueError("different receiver proof parent")
    apps, journals = transport(work, cache, record, lower)
    build = work / "issued"
    build.mkdir()
    entry = receiver.game.stage(build, sampled.HERE)
    concrete = entry.with_name(receiver.game.CONCRETE)
    receiver.receiver.observer(concrete)
    if sha(concrete) != ancestor["concrete_observer_source_sha256"]:
        raise ValueError("different concrete private-receiver projection")
    old = 'include!("../ideal-attestation/joint_game.rs");'
    new = 'include!("../ideal-attestation/causal_trial_sampling.rs");'
    source = entry.read_text()
    if source.count(old) != 1:
        raise ValueError("different sampled-game entry")
    sampler = sampled.HERE / "issued_trial_sampling.rs"
    inputs = (*poll.INPUTS, sampler, Path(__file__).resolve())
    pins = {p.name: sha(p) for p in inputs}
    shutil.copyfile(sampler, entry.with_name(sampler.name))
    entry.write_text(source.replace(old, new) + "\n#[cfg(verus_keep_ghost)] pub mod issued_trial_sampling;\n")
    poll.attach(entry)
    staged_poll = sha(entry.with_name("disclosed_poll.rs"))
    flags = receiver.flags_for(verus, apps, "issued_registered_poll", profile["imported_crates"], build)
    journal = receiver.stopped.previous.NAME
    flags.extend(["-L", f"dependency={journals}", "--extern", f"{journal}={journals}/lib{journal}.rlib",
                  "--import", f"{journal}={journals}/{journal}.vir"])
    verifier = receiver.game.issued.base
    count = verifier.strict([*flags, "--no-cheating", "--compile", entry], build)
    rejected = controls(verifier, flags, entry, build)
    if pins != {p.name: sha(p) for p in inputs}:
        raise ValueError("a registered poll source changed during verification")
    return {"sampled_game_sha256": SAMPLING_SHA, "transport_record_sha256": retained.TRANSPORT_RECORD,
            "source_sha256": pins, "staged_poll_sha256": staged_poll, "strict_verified": count, "rejected_changes": rejected}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--continuity-work", type=Path, help="exact qualified transport graph")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(qualify(Path(tmp), args.continuity_work), indent=2, sort_keys=True))
