"""Verify the V2 envelope faces the same stopped packet roster and fee."""
import argparse
import json
import os
from pathlib import Path
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
PACKET = PROOF / "padded-sensitive-worker-cost"
COMPOSITION = PROOF / "padded-host-envelope-composition"
DETERMINISTIC = PROOF / "padded-deterministic-packet-tickets"
CONTROLS = (
    ("drop_both_arm_normalizations", "normalized_arithmetic",
     "ensures modeled * mass == score * total,", "ensures modeled == score,"),
)


def check(work, focus=None):
    predecessor = runpy.run_path(str(PACKET / "check.py"))
    rank, driver, native, verus, boundary, roster, identity, count, closure = predecessor["imports"](work, focus)
    sha = rank["sha"]
    reject = runpy.run_path(str(PROOF / "padded-prompt-acceptance/check.py"))["require_rejection"]
    with native.checkout_reads() as reads:
        lib, staged = runpy.run_path(str(PACKET / "stage.py"))["stage"](work, vars(native))
    joined = COMPOSITION / "evidence.json"
    inputs = json.loads(joined.read_bytes())["inputs_sha256"]
    for name in inputs:
        path = ROOT / name
        if path.suffix == ".rs" and path.parent.name in (
                "response-token-budget", "padded-common-host-envelope",
                "padded-supported-reply-envelope", "padded-host-envelope-composition"):
            destination = lib.with_name(path.name)
            if destination.exists():
                raise ValueError(f"duplicated staged module: {path.stem}")
            shutil.copyfile(path, destination)
            with lib.open("a") as out:
                module = (f'#[path="{path.name}"] pub mod host_composition;'
                          if path.stem == "composition" else f"pub mod {path.stem};")
                out.write(module + "\n")
    source = lib.with_name("packet_rate.rs")
    shutil.copyfile(HERE / source.name, source)
    shutil.copyfile(DETERMINISTIC / "deterministic.rs", lib.with_name("deterministic.rs"))
    shutil.copyfile(HERE / "packet_chunks.rs", lib.with_name("packet_chunks.rs"))
    with lib.open("a") as out:
        out.write("pub mod deterministic;\npub mod packet_chunks;\n")
    with lib.with_name("raw_application.rs").open("a") as out:
        out.write('\n#[path="packet_rate.rs"] pub mod packet_rate;\n')
    args = [verus, "--edition=2021", "--crate-type", "lib", "--num-threads", "3",
            "--rlimit", "45", "--triggers-mode", "silent",
            *native.import_flags(roster, boundary)]
    if focus:
        results = []
        for module in ("packet_chunks", "raw_application::packet_rate"):
            code, log = driver.run([*args, "--verify-only-module", module, lib], work)
            if code:
                raise ValueError(log[-10000:])
            results.append(log.strip())
        return results

    pins = dict(closure["inputs_sha256"])

    def pin(name, digest):
        if pins.setdefault(name, digest) != digest or sha(ROOT / name) != digest:
            raise ValueError(f"changed dependency: {name}")

    for parent in (PACKET / "evidence.json", joined, DETERMINISTIC / "evidence.json"):
        pin(str(parent.relative_to(ROOT)), sha(parent))
        for name, digest in json.loads(parent.read_bytes())["inputs_sha256"].items():
            pin(name, digest)
    for path in {*staged, *reads, HERE / "check.py", HERE / "packet_rate.rs", HERE / "packet_chunks.rs"}:
        if path.is_file():
            pin(str(path.relative_to(ROOT)), sha(path))
    mode = ["--no-cheating", "--compile"]
    verified = driver.strict([*args, *mode, lib], work)
    rejected = [
        reject(driver, [*args, "--verify-only-module", "raw_application::packet_rate",
                        "--verify-function", target, lib], work, source, label, target, old, new)
        for label, target, old, new in CONTROLS
    ]
    for name, digest in pins.items():
        if sha(ROOT / name) != digest:
            raise ValueError(f"changed dependency during replay: {name}")
    return {"verified": {"boundary": count, **closure["verified"], "joined_packet_and_envelopes": verified},
            "rejected": rejected, "strict_flags": mode, "toolchain": identity, "inputs_sha256": pins}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--focus", nargs=2, metavar=("BOUNDARY", "ROSTER"))
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-packet-roster-bridge-") as path:
        print(json.dumps(check(Path(path), args.focus), indent=2, sort_keys=True))
