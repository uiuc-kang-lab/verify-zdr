"""Check pre-submission sizing against positive header returns at a fixed observation deadline."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import check_response_handoff as handoff

HERE = Path(__file__).resolve().parent
ROOT = handoff.ROOT
PARENT = Path(handoff.__file__).resolve().with_name("response-handoff-evidence.json")
PARENT_SHA = "a0d1f64cd05c9ff24c7e6e1e29ce64051fd2c684962569d0848fd2c4ee2137d3"
EXPORTS_SHA = "644f817ecb271f80966be95b4699b495d3a2a42e626dd9db0f18b756bc0920da"
OPTIMIZER = ROOT / "proof/ideal-attestation/header_deadline_mass_evidence.json"
OPTIMIZER_SHA = "c5c8e08bf70b90b29f4f8b2d367091eb236b99c34b4687326ec396f354ea761f"
ORIGINAL = ROOT / "proof/noise-packets/application_frame.rs"
IDEAL = OPTIMIZER.parent
ARTICLE = HERE / "response_header_calibration.rs"
POLICY = HERE / "handoff_profile_policy.rs"
OUTCOME = HERE / "handoff_profile_outcome.rs"
VECTORS = HERE / "handoff_profile_vectors.rs"
NAME = "handoff_calibration"
DELTA = 20
DEPS = ("confined_boundary", "client_stream", "query_driver", "wire_origin", "issued_outputs", "run_custody",
        "owned_application", "committed_application")
sha = handoff.route.sha


def application_imports(graph):
    required = set(DEPS)
    remaining = list(DEPS)
    while remaining:
        node = remaining.pop()
        for dependency in graph[node]:
            if dependency not in required:
                required.add(dependency)
                remaining.append(dependency)
    return sorted(required)



def manifest(exports, crates):
    records = []
    for name in sorted(crates):
        for filename in (name + ".vir", "lib" + name + ".rlib"):
            records.append((filename, sha(exports / filename)))
    return hashlib.sha256(json.dumps(records, separators=(",", ":")).encode()).hexdigest()


def stage(work, archive):
    for group in ("inputs_sha256", "parents_sha256"):
        for name, digest in archive[group].items():
            if sha(ROOT / name) != digest:
                raise ValueError("different public header optimizer input " + name)
    article = work / ORIGINAL.relative_to(ROOT)
    article.parent.mkdir(parents=True)
    for source in (ROOT / "tee/boundary/src/offer.rs", ROOT / "tee/boundary/src/finite_oracle.rs"):
        dest = work / source.relative_to(ROOT)
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, dest)
    # State the weighted last-row induction explicitly in the larger application proof context.
    profile = (IDEAL / "header_deadline_profile.rs").read_text()
    anchor = "        assert(starts(offer,obs[i].chunk@)==matches(a,Some(offer)));"
    if profile.count(anchor) != 1:
        raise ValueError("different public profile induction")
    profile = profile.replace(anchor, anchor + """
        assert(obs.last()==obs[i] && rows.last()==rows[i] && obs.last().tickets==rows.last().1);
        if matches(a,Some(offer)) {
            assert(hit(rows,Some(offer))==hit(rows.drop_last(),Some(offer))+rows.last().1);
            assert(score(obs,offer)==score(obs.drop_last(),offer)+obs.last().tickets);
        } else {
            assert(hit(rows,Some(offer))==hit(rows.drop_last(),Some(offer)));
            assert(score(obs,offer)==score(obs.drop_last(),offer));
        }""")
    article.with_name("header_deadline_profile.rs").write_text(profile)
    for module in (ARTICLE, POLICY, OUTCOME):
        shutil.copyfile(module, article.with_name(module.name))
    source = "\n".join(p.read_text() for p in (ORIGINAL, IDEAL / "public_response_header.rs", IDEAL / "header_deadline_mass.rs"))
    article.write_text(source + '\npub mod response_header_calibration;\ninclude!("handoff_profile_policy.rs");\n#[cfg(verus_keep_ghost)] pub mod handoff_profile_outcome;\n')
    return article


def controls(work, article, flags):
    trials = (
        ("shift_public_body_size", POLICY.name, "handoff_profile_policy", "decode",
         "let n=count-26;", "let n=count-25;", "postcondition not satisfied"),
        ("double_charge_a_wrong_size", OUTCOME.name, "handoff_profile_outcome", "exact",
         "if deadline::matches(row.1,cut::offer_for(decision.body(),cap)) && result.bytes.len()==0",
         "if result.bytes.len()==0", "assertion failed"),
    )
    rejected = []
    for label, filename, module, method, before, after, diagnostic in trials:
        source = article.with_name(filename)
        baseline = source.read_text()
        if baseline.count(before) != 1:
            raise ValueError("different calibration control site " + label)
        try:
            source.write_text(baseline.replace(before, after))
            proc = subprocess.run([*flags, "--verify-only-module", module, "--verify-function", method, article],
                                  cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        finally:
            source.write_text(baseline)
        log = proc.stdout
        if (proc.returncode != 1 or "error: " + diagnostic not in log
                or str(source) + ":" not in log
                or not re.search(r"verification results:: \d+ verified, 1 errors? \(partial verification", log)
                or re.search(r"timed out|resource limit|internal error|error\[E", log, re.I)):
            raise ValueError(f"unexpected result for {label}\n{log[-2000:]}")
        rejected.append(label)
    return rejected


def replay(work, cache):
    parent = handoff.route.receipt(PARENT, PARENT_SHA)
    archive = handoff.route.receipt(OPTIMIZER, OPTIMIZER_SHA)
    verus = handoff.route.qualified_tools(parent)
    if any(parent["tools_sha256"].get(name) != digest for name, digest in archive["tools_sha256"].items()):
        raise ValueError("the header and application proof use different tools")
    article = stage(work, archive)
    checks = {p.name: sha(p) for p in (Path(__file__), ARTICLE, POLICY, OUTCOME, VECTORS)}
    if cache is None:
        full = work / "handoff"
        full.mkdir()
        if handoff.replay(full, None) != parent:
            raise ValueError("different proof replay for the addressed response handoff")
        exports = full / "exports"
    else:
        inputs = work / "handoff-sources"
        inputs.mkdir()
        predecessor, nodes, counts, rebuilt, _, files = handoff.stage(inputs)
        if (parent["predecessor_sha256"] != handoff.PIN or parent["verified"] != counts
                or parent["qualified_affected"] != {n: counts[n] for n in rebuilt}
                or parent["new_trees_sha256"] != handoff.identity.tree_manifest(nodes, rebuilt)
                or parent["source_sha256"] != handoff.source_hashes(files)
                or parent["dependency_closure"] != handoff.route.previous.joint.inputs(nodes)
                or parent["issued_game_sha256"] != predecessor["issued_game_sha256"]):
            raise ValueError("the checked application exports differ from the current staged sources")
        exports = cache.resolve(strict=True)
        if manifest(exports, parent["verified"]) != EXPORTS_SHA:
            raise ValueError("different qualified application compiler exports")

    imports = application_imports(parent["dependency_closure"])
    flags = handoff.identity.tools.returned.parent.tools.verify_flags(verus, exports, NAME, imports)
    # The verifier's crate search directory contains authenticated application imports.
    # Write this independent downstream crate's outputs to the new replay directory.
    flags[flags.index("--out-dir") + 1] = work
    n = handoff.identity.tools.base.strict([*flags, "--no-cheating", "--compile", article], work)
    if n != archive["verified"] + DELTA:
        raise ValueError(f"unexpected calibrated-application proof count {n}")
    binary = work / "public-policy-vectors"
    subprocess.run(["rustc", "--edition=2021", "-C", "opt-level=2", "-L", f"dependency={verus.parent}",
                    "-L", f"dependency={exports}", "--extern", f"{NAME}={work}/lib{NAME}.rlib",
                    VECTORS, "-o", binary], cwd=work, check=True)
    vectors = subprocess.check_output([binary], text=True, cwd=work).strip()
    if vectors != "11 addressed decisions checked on public tables and weighted header prefixes":
        raise ValueError("unexpected public policy vector result")
    rejected = controls(work, article, flags)
    if checks != {p.name: sha(p) for p in (Path(__file__), ARTICLE, POLICY, OUTCOME, VECTORS)}:
        raise ValueError("a calibration input changed during checking")
    if cache is not None and manifest(exports, parent["verified"]) != EXPORTS_SHA:
        raise ValueError("application imports changed during calibration")
    return {"response_handoff_sha256": PARENT_SHA, "header_optimizer_sha256": OPTIMIZER_SHA,
            "application_verified": parent["verified"], "optimizer_and_bridge_verified": n,
            "imported_crates": imports, "source_sha256": checks, "staged_profile_sha256": sha(article.with_name("header_deadline_profile.rs")),
            "rejected_changes": rejected, "public_policy_vectors": vectors,
            "tools_sha256": parent["tools_sha256"], "rustc_sha256": parent["rustc_sha256"]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exports", type=Path, help="use the pinned compiler exports of the checked response handoff")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as path:
        record = replay(Path(path), args.exports)
    print(json.dumps(record, indent=2, sort_keys=True))
