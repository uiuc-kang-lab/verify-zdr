"""Replay addressed V2 decisions on public development headers held out of the reference table."""
import argparse
from contextlib import ExitStack
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import tempfile
from threading import Timer

import check_handoff_calibration as previous

HERE = Path(__file__).resolve().parent
ROOT = previous.ROOT
PARENT = Path(previous.__file__).resolve().with_name("handoff-calibration-evidence.json")
PARENT_SHA = "c53df6c66aa9be172ce36d7a5e470fe240be80142811b03864087381f9a434f4"
ARCHIVE = ROOT / "proof/ideal-attestation/committed_header_writes_evidence.json"
ARCHIVE_SHA = "eb6aeb64decd29c6aee1e2f8a98b07de02ce26c0655f1d74523408ddab93fcb9"
EXTRACTOR = ARCHIVE.with_name("committed_header_public_replay.py")
VECTOR = HERE / "archived_handoff_profile.rs"
sha = previous.sha


def archived_relay():
    archive = previous.handoff.route.receipt(ARCHIVE, ARCHIVE_SHA)
    for group in ("inputs_sha256", "parents_sha256"):
        for name, digest in archive[group].items():
            if sha(ROOT / name) != digest:
                raise ValueError("different recorded public-header input " + name)
    spec = importlib.util.spec_from_file_location("development_relay", EXTRACTOR)
    extractor = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(extractor)
    return archive["public_wire_replay"], extractor


NAMES = ("honest", "model-answer")
SELECTED = (
    "selected pooled 0 0 0000001a",
    "selected pooled 1 0 0000001a",
    "selected model-answer-only 0 10 00000024",
    "selected model-answer-only 1 10 00000024",
)
RETURNED = (
    "returned 0 3 000000 true true",
    "returned 0 4 1a true false",
    "returned 1 3 000000 true true",
    "returned 1 4 24 false true",
)


def project(archive, service, public_transfer):
    path, schedule, pinned = archive
    raw = Path(path).read_bytes()
    if hashlib.sha256(raw).hexdigest() != pinned:
        raise ValueError("unexpected public development archive "+path.name)
    relay = json.loads(raw)["schedules"]["max"][schedule]["relay"]
    return public_transfer(relay, service)


def exercise(binary, archives, public_transfer):
    if tuple(schedule for _, schedule, _ in archives) != NAMES:
        raise ValueError("unexpected development archive cases")
    original = [project(row, "original", public_transfer) for row in archives]
    with ExitStack() as stack:
        process = stack.enter_context(subprocess.Popen([binary], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True))
        deadline = Timer(60, process.kill)
        deadline.start()
        stack.callback(deadline.cancel)
        for schedule, (header, _) in zip(NAMES, original):
            process.stdin.write(f"original {schedule} {header}\n")
        process.stdin.flush()
        decisions = tuple(process.stdout.readline().rstrip("\n") for _ in SELECTED)
        if decisions != SELECTED:
            raise ValueError(f"different public handoff choices: {decisions}")

        # Decisions for both addresses and both profiles have already returned.
        held_out = [project(row, "framed", public_transfer) for row in archives]
        for socket, (header, cuts) in enumerate(held_out):
            offset = 0
            word = bytes.fromhex(header)
            for count in cuts:
                part = word[offset:offset+count]
                if not 0 < count <= len(word)-offset:
                    raise ValueError("invalid archived relay chunk")
                process.stdin.write(f"piece {socket} {part.hex()}\n")
                offset += count
            if offset != 4:
                raise ValueError("incomplete archived relay header")
        process.stdin.close()
        returned = tuple(process.stdout.read().splitlines())
        if process.wait(timeout=30) != 0 or returned != RETURNED:
            raise ValueError(f"different held-out handoff result: {returned}")
    return {
        "public_projection": {"original": original, "framed": held_out},
        "selected_before_held_out": list(decisions),
        "returned_header_prefixes": list(returned),
    }


def replay(work, imports):
    if sha(PARENT) != PARENT_SHA:
        raise ValueError("different qualified V2 sizing policy")
    parent = json.loads(PARENT.read_bytes())
    if any(sha(PARENT.parent / name) != digest for name, digest in parent["source_sha256"].items()):
        raise ValueError("different qualified V2 sizing source")
    archive, extractor = archived_relay()
    qualified = previous.replay(work, imports)
    if qualified != parent:
        raise ValueError("a different response-size policy was qualified")
    exports = work / "handoff/exports" if imports is None else imports.resolve()
    verus = previous.handoff.route.qualified_tools(parent)
    binary = work / "archived-policy"
    subprocess.run(["rustc", "--edition=2021", "-C", "opt-level=2", "-L", f"dependency={verus.parent}",
                    "-L", f"dependency={exports}", "--extern", f"handoff_calibration={work}/libhandoff_calibration.rlib",
                    VECTOR, "-o", binary], cwd=work, check=True)
    result = exercise(binary, extractor.ARCHIVES, extractor.public_transfer)
    if json.loads(json.dumps(result["public_projection"])) != archive["public_transfer_projection"]:
        raise ValueError("the public header projection differs from the verified relay archive")
    return {"handoff_calibration_sha256": PARENT_SHA, "development_relay_sha256": ARCHIVE_SHA,
            "source_sha256": {p.name: sha(p) for p in (Path(__file__), VECTOR, EXTRACTOR)}, **result}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exports", type=Path, help="use the pinned application compiler imports")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as path:
        result = replay(Path(path), args.exports)
    print(json.dumps(result, indent=2, sort_keys=True))
