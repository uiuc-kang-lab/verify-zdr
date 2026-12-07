"""Verify the preselected sizing decision, its immediate live return, and the first stopped response difference."""
import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import check_response_deadline as apps

previous = apps.calibration
handoff = apps.handoff
HERE = apps.HERE
PROFILE = HERE / "handoff-calibration-evidence.json"
PROFILE_SHA = "c53df6c66aa9be172ce36d7a5e470fe240be80142811b03864087381f9a434f4"
APPLICATIONS = HERE / "response-deadline-evidence.json"
APPLICATIONS_SHA = "6dc1fb58cd01ce6441d72172af3ccd9e2b9cb9d778aed5d25205d89b34755c2f"
EXPORTS_SHA = "c8bee0264c66753daef105c005256c2ea4c4774cc9e2cbc31824e9a9326f9150"
MODULES = ("response_deadline_record", "stopped_response_composition", "stopped_response_population")
BODIES = 10
sha = apps.sha


def stage(work):
    if sha(PROFILE) != PROFILE_SHA:
        raise ValueError("different public sizing calibration")
    profile = json.loads(PROFILE.read_bytes())
    for name, digest in profile["source_sha256"].items():
        if sha(HERE / name) != digest:
            raise ValueError("different calibrated public sizing source " + name)
    archive = handoff.route.receipt(previous.OPTIMIZER, previous.OPTIMIZER_SHA)
    if profile["header_optimizer_sha256"] != previous.OPTIMIZER_SHA:
        raise ValueError("different public header optimizer")
    article = previous.stage(work, archive)
    if sha(article.with_name("header_deadline_profile.rs")) != profile["staged_profile_sha256"]:
        raise ValueError("different staged public header induction")
    for module in MODULES:
        shutil.copyfile(HERE / (module + ".rs"), article.with_name(module + ".rs"))
        with article.open("a") as stream:
            cfg = "" if module == "response_deadline_record" else "#[cfg(verus_keep_ghost)] "
            stream.write(f"\n{cfg}pub mod {module};\n")
    return article, profile


def application_exports(work, cache, record):
    if cache is None:
        full = work / "applications"
        full.mkdir()
        if apps.replay(full, None) != record:
            raise ValueError("different replay of the immediate writer application graph")
        return full / "exports"
    source = work / "application-sources"
    source.mkdir()
    parent, nodes, counts, affected = apps.stage(source)
    if (record["handoff_sha256"] != previous.PARENT_SHA or record["verified"] != counts
            or record["issued_game_sha256"] != parent["issued_game_sha256"]
            or record["qualified_affected"] != {n: counts[n] for n in affected}
            or record["new_trees_sha256"] != handoff.identity.tree_manifest(nodes, affected)
            or record["dependency_closure"] != handoff.route.previous.joint.inputs(nodes)):
        raise ValueError("different source graph for the immediate response returns")
    exports = cache.resolve(strict=True)
    if previous.manifest(exports, counts) != EXPORTS_SHA:
        raise ValueError("different immediate writer compiler exports")
    return exports


def controls(work, article, flags):
    mutations = (
        ("withhold_an_enabled_offer", "response_deadline_record", "committed_round",
         "app.submit_prepared_causal(enabled,decision)", "app.submit_prepared_causal(false,decision)"),
        ("swap_first_public_causes", "stopped_response_composition", "first_event",
         "else if self.matches(i){Cause::MatchedEmpty}else{Cause::WrongOffer}",
         "else if self.matches(i){Cause::WrongOffer}else{Cause::MatchedEmpty}"),
        ("select_only_after_a_current_mismatch", "stopped_response_population", "prior_only",
         "&&& s.lv().take(i)==s.rv().take(i)",
         "&&& s.lv().take(i)==s.rv().take(i) && i<s.lv().len() && i<s.rv().len() && s.lv()[i].0!=s.rv()[i].0"),
    )
    rejected = []
    for label, module, method, original, altered in mutations:
        source = article.with_name(module + ".rs")
        baseline = source.read_text()
        if baseline.count(original) != 1:
            raise ValueError("different stopped response control site " + label)
        try:
            source.write_text(baseline.replace(original, altered))
            proc = subprocess.run([*flags, "--verify-only-module", module, "--verify-function", method, article],
                                  cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        finally:
            source.write_text(baseline)
        if (proc.returncode != 1 or str(source) + ":" not in proc.stdout
                or not re.search(r"error: (postcondition not satisfied|assertion failed)", proc.stdout)
                or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors? \(partial verification", proc.stdout)
                or re.search(r"timed out|resource limit|internal error|error\[E", proc.stdout, re.I)):
            raise ValueError(f"unexpected result for {label}\n{proc.stdout[-2200:]}")
        rejected.append(label)
    return rejected


def replay(work, cache):
    record = handoff.route.receipt(APPLICATIONS, APPLICATIONS_SHA)
    verus = handoff.route.qualified_tools(record)
    article, profile = stage(work)
    if (profile["response_handoff_sha256"] != record["handoff_sha256"]
            or profile["rustc_sha256"] != record["rustc_sha256"] or profile["tools_sha256"] != record["tools_sha256"]):
        raise ValueError("different proof parents for the stopped response")
    files = [Path(__file__), *(HERE / (module + ".rs") for module in MODULES)]
    sources = handoff.source_hashes(files)
    exports = application_exports(work, cache, record)
    imports = previous.application_imports(record["dependency_closure"])
    if imports != profile["imported_crates"]:
        raise ValueError("different calibration imports")
    flags = handoff.identity.tools.returned.parent.tools.verify_flags(verus, exports, previous.NAME, imports)
    flags[flags.index("--out-dir") + 1] = work
    n = handoff.identity.tools.base.strict(
        [*flags, "--no-cheating", "--compile", "--export", work / (previous.NAME + ".vir"), article], work)
    if n != profile["optimizer_and_bridge_verified"] + BODIES:
        raise ValueError(f"unexpected stopped response proof count {n}")
    rejected = controls(work, article, flags)
    if handoff.source_hashes(files) != sources or cache is not None and previous.manifest(exports, record["verified"]) != EXPORTS_SHA:
        raise ValueError("a stopped response proof input changed during verification")
    return {"immediate_application_sha256": APPLICATIONS_SHA, "public_calibration_sha256": PROFILE_SHA,
            "verified": n, "additional_verified": BODIES, "imported_crates": imports, "source_sha256": sources,
            "rejected_changes": rejected, "issued_game_sha256": record["issued_game_sha256"],
            "tools_sha256": record["tools_sha256"], "rustc_sha256": record["rustc_sha256"]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exports", type=Path, help="use the authenticated immediate writer application compiler exports")
    parser.add_argument("--work", type=Path, help="retain the staged article and its checked compiler outputs in a new directory")
    args = parser.parse_args()
    if args.work is not None:
        args.work.mkdir()
        result = replay(args.work.resolve(), args.exports)
    else:
        with tempfile.TemporaryDirectory() as path:
            result = replay(Path(path), args.exports)
    print(json.dumps(result, sort_keys=True, indent=2))
