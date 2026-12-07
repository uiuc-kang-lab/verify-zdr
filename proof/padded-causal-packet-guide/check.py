"""Verify the actual raw packet transitions and their causal host-round adapter."""
import json
from pathlib import Path
import runpy
import shutil
import tempfile


HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
COMMON = PROOF / "padded-raw-common-simulator"
HOST = PROOF / "padded-common-host-envelope"
PACKET = PROOF / "padded-packet-roster-bridge"
DETERMINISTIC = PROOF / "padded-deterministic-packet-tickets"
CONTROLS = (
    ("allow_the_host_to_change_an_unfinished_action", "refuses_changed_action",
     "at.remaining == 0 || selected(p, at.state.local) != Some(action)", "at.remaining == 0"),
    ("drop_original_private_replies", "preserve_row",
     "environment: observed.private,", "environment: seq![],"),
    ("accept_a_row_from_another_signal", "check_append",
     "if seen == old.push(row) && row.signal == signal", "if seen == old.push(row)"),
)


def stage(work, native):
    lib, paths = runpy.run_path(str(COMMON / "check.py"))["stage"](work, vars(native))
    modules = runpy.run_path(str(HOST / "check.py"))["MODULES"]
    sources = [
        *(PROOF / "response-token-budget" / (module + ".rs") for module in modules),
        HOST / "envelope.rs",
        DETERMINISTIC / "deterministic.rs",
        PACKET / "packet_chunks.rs",
        HERE / "causal.rs",
    ]
    with lib.open("a") as out:
        for path in sources:
            dst = lib.with_name(path.name)
            if dst.exists():
                raise ValueError(f"duplicate proof module: {path.name}")
            shutil.copyfile(path, dst)
            out.write(f"pub mod {path.stem};\n")
    return lib, [*paths, *sources, COMMON / "check.py", HOST / "check.py"]


def check(work, prepared=None):
    salt = PROOF / "padded-public-salt-extract" / "check.py"
    if prepared is None:
        prepared = runpy.run_path(str(salt))["imports"](work)
    rank, driver, native, verus, boundary, roster, identity, count, closure = prepared
    sha = rank["sha"]
    pins = dict(closure["inputs_sha256"])

    def pin(name, digest):
        if pins.setdefault(name, digest) != digest or sha(ROOT / name) != digest:
            raise ValueError(f"proof dependency changed: {name}")

    receipts = [parent / "evidence.json" for parent in (COMMON, HOST, PACKET, DETERMINISTIC)]
    for path in receipts:
        pin(str(path.relative_to(ROOT)), sha(path))
        for name, digest in json.loads(path.read_bytes())["inputs_sha256"].items():
            pin(name, digest)
    with native.checkout_reads() as reads:
        lib, paths = stage(work, native)
    for path in {*paths, *reads, HERE / "check.py", salt}:
        if path.is_file():
            pin(str(path.relative_to(ROOT)), sha(path))

    args = rank["flags"](verus, boundary, roster)
    mode = ["--no-cheating", "--compile"]
    verified = driver.strict([*args, *mode, lib], work)
    source = lib.with_name("causal.rs")
    reject_path = PROOF / "padded-prompt-acceptance" / "check.py"
    pin(str(reject_path.relative_to(ROOT)), sha(reject_path))
    reject = runpy.run_path(str(reject_path))["require_rejection"]
    rejected = [
        reject(driver, [*args, "--verify-only-module", "causal", "--verify-function", target, lib],
               work, source, label, target, old, new)
        for label, target, old, new in CONTROLS
    ]
    for name, digest in pins.items():
        if sha(ROOT / name) != digest:
            raise ValueError(f"changed dependency during replay: {name}")
    return {
        "verified": {"boundary": count, **closure["verified"], "raw_causal_guide": verified},
        "rejected": rejected,
        "strict_flags": mode,
        "toolchain": identity,
        "inputs_sha256": pins,
    }


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="padded-causal-packet-guide-") as directory:
        print(json.dumps(check(Path(directory)), indent=2, sort_keys=True))
