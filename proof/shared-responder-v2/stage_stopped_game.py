"""Stage the original issued application bound and check its stopped-response specialization."""
import hashlib
import json
import os
import re
from pathlib import Path
import shutil

import check_handoff_calibration as calibration
import check_issued_bound as issued

CONCRETE = "concrete_response_round.rs"
FILES = ("stopped_response_game.rs", "stopped_response_issued.rs", CONCRETE)
NAME = "stopped_issued_response"
ISSUED = issued.HERE / "issued-bound-evidence.json"
ISSUED_SHA = "d5e94695b59d8f2ac7cf8b2ed858f63c56a5de39b7d0b5ea2731a3746aeb948e"
sha = issued.base.sha


def stage(work, sources):
    """Use the archived checked interleaved game, generated polynomial and signed reductions."""
    archive = json.loads(ISSUED.read_bytes())
    mixed = json.loads(issued.MIXED.read_bytes())
    game = json.loads(issued.GAME.read_bytes())
    if (sha(ISSUED) != ISSUED_SHA
            or any(sha(issued.ROOT / name) != digest for name, digest in archive["source_sha256"].items())
            or any(sha(issued.ROOT / name) != digest for name, digest in mixed["inputs_sha256"].items())
            or any(sha(issued.ROOT / name) != digest for name, digest in game["source_sha256"].items())
            or hashlib.sha256(issued.generate().encode()).hexdigest() != game["game_sha256"]):
        raise ValueError("different archived issued application, shared game or source verifier")
    issued.stage(work)
    if issued.source_tree(work / "src") != mixed["staged_boundary_source_tree_sha256"]:
        raise ValueError("different measured-prefix source tree")
    bound = game["computational_bounds"]["bit_secrecy"]
    entry, expression = issued.article(work, bound)
    if hashlib.sha256(expression.encode()).hexdigest() != archive["expression_sha256"]:
        raise ValueError("different generated issued-game arithmetic")
    for filename in FILES:
        shutil.copyfile(sources / filename, entry.parent / filename)
    with entry.open("a") as source:
        for filename in FILES:
            cfg = "" if filename == CONCRETE else "#[cfg(verus_keep_ghost)] "
            source.write(f"\n{cfg}pub mod {Path(filename).stem};\n")
    return entry


def controls(work, article, flags):
    fallback = "            },\n            _=>Category::Residual,\n        }"
    mutations = (
        ("ignore_nonresponse_difference_with_equal_journals", "stopped_response_game", "partition", fallback,
         fallback.replace("            _=>", "            Some(z) if z.left==z.right => Category::Agree,\n            _=>"),
         "assertion failed", "assert((c==Category::Agree)==(a==b))"),
        ("swap_private_attempt_and_context", "concrete_response_round", "decoded",
         "PrivateReply{address:a,reply:Reply::Record(bytes)}",
         "PrivateReply{address:(a.1,a.0),reply:Reply::Record(bytes)}", "postcondition not satisfied", None),
    )
    rejected = []
    for label, module, method, before, after, diagnostic, site in mutations:
        source = article.with_name(module + ".rs")
        original = source.read_text()
        if original.count(before) != 1:
            raise ValueError("different whole-game control site " + label)
        try:
            source.write_text(original.replace(before, after))
            status, log = issued.base.checked([*flags, "--verify-only-module", module,
                                               "--verify-function", method, article], work)
        finally:
            source.write_text(original)
        if (status != 1 or "error: " + diagnostic not in log or str(source) + ":" not in log
                or (site is not None and site not in log)
                or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", log)
                or re.search(r"error\[E|reached the resource limit|timed out|internal error", log, re.I)):
            raise ValueError(f"unexpected result for {label}\n{log[-1800:]}")
        rejected.append(label)
    return rejected


def verify(work, sources, app_exports, calibration_exports, app_record, expected_apps, expected_calibration):
    """Caller supplies the qualified compiler-manifest values from its contemporaneous parent replay."""
    work.mkdir(parents=True, exist_ok=True)
    if any(work.iterdir()):
        raise ValueError("the whole-game verifier needs an empty staging directory")
    app_exports = app_exports.resolve(strict=True)
    calibration_exports = calibration_exports.resolve(strict=True)
    names = calibration.application_imports(app_record["dependency_closure"])
    if (calibration.manifest(app_exports, app_record["verified"]) != expected_apps
            or calibration.manifest(calibration_exports, [calibration.NAME]) != expected_calibration):
        raise ValueError("different stopped response or application compiler exports")
    archive = json.loads(ISSUED.read_bytes())
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    if any(sha(verus.parent / name) != digest for name, digest in archive["tools_sha256"].items()):
        raise ValueError("different whole-game verifier")
    article = stage(work, sources)
    flags = calibration.handoff.identity.tools.returned.parent.tools.verify_flags(verus, app_exports, NAME, names)
    flags[flags.index("--num-threads") + 1] = "1"
    flags[flags.index("--out-dir") + 1] = work
    parent = calibration.NAME
    flags.extend(["-L", f"dependency={calibration_exports}",
                  "--extern", f"{parent}={calibration_exports}/lib{parent}.rlib",
                  "--import", f"{parent}={calibration_exports}/{parent}.vir"])
    sources_sha = {p.name: sha(p) for p in [Path(__file__), *[sources / f for f in FILES]]}
    total = issued.base.strict([*flags, "--no-cheating", "--compile", article], work)
    rejected = controls(work, article, flags)
    if (sources_sha != {p.name: sha(p) for p in [Path(__file__), *[sources / f for f in FILES]]}
            or calibration.manifest(calibration_exports, [calibration.NAME]) != expected_calibration
            or calibration.manifest(app_exports, app_record["verified"]) != expected_apps):
        raise ValueError("a whole-game proof input changed during its replay")
    return {"issued_bound_sha256": ISSUED_SHA, "issued_expression_sha256": archive["expression_sha256"],
            "issued_game_sha256": json.loads(issued.GAME.read_bytes())["game_sha256"],
            "application_import_manifest_sha256": expected_apps, "stopped_import_manifest_sha256": expected_calibration,
            "issued_and_stopped_application_verified": total,
            "source_sha256": sources_sha, "rejected_change": rejected[0], "rejected_changes": rejected}
