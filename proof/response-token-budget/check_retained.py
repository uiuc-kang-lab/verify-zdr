"""Qualify the private read through the selected producer and its addressed header sample."""
import argparse
import importlib.util
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import continuity
from submission_binding import strengthen

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("response_token_qualification", HERE / "check.py")
token = importlib.util.module_from_spec(spec)
spec.loader.exec_module(token)
registered = token.registered
receiver = token.receiver
TOKEN_RECORD = "c1b8eeb78db194675602592477fd7bd714674fa7addd98ca8fae48150cdf398e"
TRANSPORT_RECORD = "98434475b55d22082b003e186205132e23296fd9222808c6728d64e1a0301409"
COMPILER_FIELDS = ("application_exports_sha256", "journal_exports_sha256")
EXTENSIONS = ("retained_request", "private_receipt")
CONTROLS = {
    "issue_origin_for_another_read": ("retained_request", "begin", "o.read.socket==socket", "o.read.socket!=socket"),
    "deliver_private_result_during_write_return": (
        "retained_request", "step", "Result::Applied(app.returned(s,output,ok))",
        "{let _=app.complete(s); Result::Applied(app.returned(s,output,ok))}"),
    "use_other_seat_for_model": ("retained_request", "prepare_and_sample", "if !app.prepare_response(socket)",
                                 "if !app.prepare_response(socket^1)"),
    "credit_an_unflushed_receipt": ("private_receipt", "complete",
        "writer.part()==real::owned_records::Part::Done", "writer.part()==real::owned_records::Part::Flush"),
}


def qualify(work, exports, journals):
    files = [HERE / (s + ".rs") for s in (*token.MODULES, "main", *EXTENSIONS)]
    files.extend((Path(__file__).resolve(), HERE / "submission_binding.py", HERE / "continuity.py",
                  HERE / "check.py"))
    hashes = {path.name: registered.sha(path) for path in files}
    _, profile, lower = receiver.authenticated_inputs()
    verus = receiver.handoff.route.qualified_tools(lower)
    for name in (*token.MODULES, "main", *EXTENSIONS):
        shutil.copyfile(HERE / (name + ".rs"), work / (name + ".rs"))
    strengthen(work / "submission.rs")
    root = work / "main.rs"
    root.write_text(root.read_text() + "".join(f"\npub mod {name};\n" for name in EXTENSIONS))
    names = sorted(set(profile["imported_crates"]) | {"cli_input"})
    flags = receiver.flags_for(verus, exports, "retained_request_application", names, work)
    flags[flags.index("--crate-type")+1] = "bin"
    journal = receiver.stopped.previous.NAME
    flags.extend(["-L", f"dependency={journals}", "--extern", f"{journal}={journals}/lib{journal}.rlib",
                  "--import", f"{journal}={journals}/{journal}.vir"])
    verifier = receiver.game.issued.base
    count = verifier.strict([*flags, "--no-cheating", "--compile", root], work)
    binary = work / "retained_request_application"
    lengths = json.loads(subprocess.check_output([binary], cwd=work, text=True, timeout=120))
    previous = registered.authenticate(HERE / "evidence.json", TOKEN_RECORD)
    if lengths != previous["singleton_body_lengths"]:
        raise ValueError("different public decoder lengths on the rebuilt graph")
    for label, (module, method, before, after) in CONTROLS.items():
        source = work / (module + ".rs")
        original = source.read_text()
        if original.count(before) != 1:
            raise ValueError("ambiguous source control " + label)
        try:
            source.write_text(original.replace(before, after))
            status, log = verifier.checked([*flags, "--verify-only-module", module,
                                            "--verify-function", method, root], work)
        finally:
            source.write_text(original)
        if (status != 1 or not re.search(r"verification results:: \d+ verified, 1 errors?\b", log)
                or not re.search(r"error: (assertion failed|postcondition not satisfied|precondition not satisfied)", log)
                or re.search(r"resource limit|timed out|internal error|error\[E", log, re.I)
                or str(source) + ":" not in log):
            raise ValueError(label + "\n" + log)
    if any(registered.sha(path) != hashes[path.name] for path in files):
        raise ValueError("changed input during retained request verification")
    return {
        "verified_bodies": count, "rejected_changes": sorted(CONTROLS),
        "public_length_set_replayed": True,
        "staged_submission_sha256": registered.sha(work / "submission.rs"),
        "source_sha256": hashes,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--qualified-work", type=Path, help="authenticated baseline compiler outputs for the rebuild")
    parser.add_argument("--continuity-work", type=Path, help="previously qualified transport graph with matching compiler digests")
    args = parser.parse_args()
    if args.qualified_work and args.continuity_work:
        parser.error("choose either the baseline or the qualified transport graph")
    receipt = registered.authenticate(HERE / "continuity-evidence.json", TRANSPORT_RECORD)
    baseline = registered.authenticate(HERE / "evidence.json", TOKEN_RECORD)
    for path, digest in baseline["source_sha256"].items():
        if registered.sha(token.ROOT / path) != digest:
            raise ValueError("changed token proof input " + path)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        if args.continuity_work:
            base = args.continuity_work.resolve(strict=True)
            _, _, lower = receiver.authenticated_inputs()
            manifest = receiver.stopped.previous.manifest
            if (manifest(base / "applications/exports", lower["dependency_closure"]) != receipt[COMPILER_FIELDS[0]]
                    or manifest(base / "journals", [receiver.stopped.previous.NAME]) != receipt[COMPILER_FIELDS[1]]):
                raise ValueError("unrecognized compiler outputs in transport cache")
        else:
            base = work / "graph"
            base.mkdir()
            graph = continuity.check(base, args.qualified_work)
            # Rust compiler artifacts can encode the absolute build directory.
            if {k: v for k, v in graph.items() if k not in COMPILER_FIELDS} != {
                    k: v for k, v in receipt.items() if k not in COMPILER_FIELDS}:
                raise ValueError("different qualified transport graph")
        result = qualify(work, base / "applications/exports", base / "journals")
        result["transport_record_sha256"] = TRANSPORT_RECORD
        result["token_record_sha256"] = TOKEN_RECORD
        print(json.dumps(result, sort_keys=True, indent=2))
