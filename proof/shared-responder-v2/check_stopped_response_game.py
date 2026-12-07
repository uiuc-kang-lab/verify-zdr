"""Replay the two exterior stopped-history costs and the original signed issued-game bound together."""
import argparse
import json
from pathlib import Path
import tempfile

import check_stopped_response_composition as stopped
import stage_stopped_game as game

apps = stopped.apps
calibration = stopped.previous
HERE = stopped.HERE
COMPOSITION = HERE / "stopped-response-composition-evidence.json"
COMPOSITION_SHA = "f5d6ce6e1d0fc2c897f0bf50cbe0a6e25ba9166baadd82ac93b4f4099f13936e"
CALIBRATION_EXPORTS_SHA = "6dcb4f91fe76b05979ab05f29ce7d183965ba171a561bf806e7545bdc991a6d9"
GAME_BODIES = 326


def replay(work, app_cache=None, journal_cache=None):
    complete = apps.handoff.route.receipt(COMPOSITION, COMPOSITION_SHA)
    application = apps.handoff.route.receipt(stopped.APPLICATIONS, stopped.APPLICATIONS_SHA)
    if complete["immediate_application_sha256"] != stopped.APPLICATIONS_SHA:
        raise ValueError("different application root for the stopped response composition")
    if journal_cache is None:
        journals = work / "journals"
        journals.mkdir()
        if stopped.replay(journals, app_cache) != complete:
            raise ValueError("different stopped response population replay")
        exports = app_cache if app_cache is not None else journals / "applications/exports"
    else:
        if app_cache is None:
            raise ValueError("cached stopped journals require their matching application exports")
        # Reconstruct both source parents before consuming either compiler import.
        staged = work / "staged"
        staged.mkdir()
        exports = stopped.application_exports(staged, app_cache, application)
        stopped.stage(staged)
        journals = journal_cache.resolve(strict=True)
        if calibration.manifest(journals, [calibration.NAME]) != CALIBRATION_EXPORTS_SHA:
            raise ValueError("different stopped journal compiler exports")
    names = list(application["verified"])
    app_manifest = calibration.manifest(exports, names)
    journal_manifest = calibration.manifest(journals, [calibration.NAME])
    result = game.verify(work / "issued", HERE, exports, journals, application, app_manifest, journal_manifest)
    if (result["issued_game_sha256"] != complete["issued_game_sha256"]
            or result["issued_and_stopped_application_verified"] != GAME_BODIES
            or calibration.manifest(exports, names) != app_manifest
            or calibration.manifest(journals, [calibration.NAME]) != journal_manifest):
        raise ValueError("different whole-game qualification")
    # Compiler objects can embed the temporary source path. The portable record
    # authenticates the complete source derivation, tools, checked game and controls.
    for key in ("application_import_manifest_sha256", "stopped_import_manifest_sha256"):
        result.pop(key)
    files = (Path(__file__), Path(game.__file__), *(HERE / n for n in game.FILES))
    result["source_sha256"] = apps.handoff.source_hashes(files)
    result["stopped_response_composition_sha256"] = COMPOSITION_SHA
    result["immediate_application_sha256"] = stopped.APPLICATIONS_SHA
    result["tools_sha256"] = complete["tools_sha256"]
    result["rustc_sha256"] = complete["rustc_sha256"]
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exports", type=Path, help="authenticated compiler exports of the immediate writer graph")
    parser.add_argument("--journal-exports", type=Path, help="matching authenticated stopped response compiler outputs")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        record = replay(Path(tmp), args.exports, args.journal_exports)
    print(json.dumps(record, sort_keys=True, indent=2))
