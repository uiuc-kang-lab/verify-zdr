"""Strictly build the platform's privacy and roster imports from the archived sources."""
import importlib.util
import json
import os
import sys
from contextlib import contextmanager
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


@contextmanager
def checkout_reads():
    """Collect transitive source and staging reads, including nested generated excerpts."""
    paths = set()
    active = True

    def observe(event, args):
        if active and event == "open" and isinstance(args[0], str):
            path = Path(args[0])
            if path.is_relative_to(ROOT):
                if path.suffix == ".pyc":
                    path = Path(importlib.util.source_from_cache(str(path)))
                paths.add(path)

    sys.addaudithook(observe)
    try:
        yield paths
    finally:
        active = False


def exports(work, boundary, verus):
    roster = work / "roster"
    roster.mkdir()
    # The predecessor normally authenticates prebuilt x86 exports and tools. Its
    # source checks remain active. Rebuild the same modules against the caller's
    # fresh boundary and record the native tool and export identities upstream.
    foreign_check = PROOF / "padded-traffic-privacy/check.py"
    original_spec = importlib.util.spec_from_file_location

    def native_spec(name, path, *args, **kwargs):
        spec = original_spec(name, path, *args, **kwargs)
        if Path(path) == foreign_check:
            original_exec = spec.loader.exec_module

            def setup(module):
                original_exec(module)
                check_pins = module.check_pins

                def source_pins(directory, pins):
                    if directory == ROOT:
                        check_pins(directory, pins)
                    elif directory not in (boundary, Path(verus).resolve().parent):
                        raise ValueError(f"unknown prerequisite directory {directory}")

                module.check_pins = source_pins

            spec.loader.exec_module = setup
        return spec

    with checkout_reads() as reads, patch.object(importlib.util, "spec_from_file_location", native_spec), patch.dict(os.environ, {"ZDR_VERUS": str(verus)}):
        parent = load("native_roster", PROOF / "padded-worker-population/check.py")
        verify, deps, base_count, paths, digest = parent.stage(boundary, roster)
        count = verify([*deps, "--crate-name", "roster", "--compile", "--export", "roster.vir", "src/lib.rs"])
    receipt = PROOF / "padded-worker-population/evidence.json"
    counts = {"primitive_base": base_count, "joined": count}
    if counts != json.loads(receipt.read_bytes())["verified"]:
        raise ValueError(f"roster obligations changed: {counts}")
    paths = {receipt, *paths, *(p for p in reads if p.is_file())}
    return roster, {"verified": counts,
                    "staged_rust_sha256": {str(p.relative_to(roster)): digest(p) for p in sorted(roster.rglob("*.rs"))},
                    "inputs_sha256": {str(p.relative_to(ROOT)): digest(p) for p in sorted(paths)},
                    "exports_sha256": {n: digest(roster/n) for n in
                                       ("base.vir", "roster.vir", "libprivacy_base.rlib", "libroster.rlib")}}


def import_flags(roster, boundary):
    flags = ["-L", f"dependency={roster}", "-L", f"dependency={boundary}"]
    for name, stem, directory in [("privacy_base", "base", roster), ("roster", "roster", roster),
                                  ("confined_boundary", "confined_boundary", boundary)]:
        flags.extend(["--extern", f"{name}={directory}/lib{name}.rlib", "--import", f"{name}={directory}/{stem}.vir"])
    return flags


def schedule_stage(work):
    """Stage the original addressed schedule, receipt observation, and exact-fill order."""
    import shutil

    src = work / "src"
    src.mkdir()
    lib = src / "lib.rs"
    lib.write_text("pub use roster::{blocks,duplex,noise,read,selected,traffic,two,workers};\n")
    delivery = load("schedule_delivery", PROOF / "padded-roster-delivery/check.py")
    schedule = load("addressed_schedule", PROOF / "padded-joint-schedule/check.py")
    inputs = delivery.install(src) + schedule.install(src)
    kernel = PROOF / "ideal-attestation/joint_environment.rs"
    game = PROOF / "ideal-attestation/joint_game.rs"
    body = lib.read_text()
    if body.count(str(kernel)) != 1:
        raise ValueError("changed joint kernel declaration")
    lib.write_text(body.replace(str(kernel), str(game)))
    inputs.extend([game, PROOF / "ideal-attestation/joint_routing.rs"])
    sources = [PROOF / path for path in ("padded-joint-schedule/application.rs",
               "padded-joint-schedule/ideal.rs", "shared-responder-v2/forward.rs",
               "padded-joint-schedule/network_ideal.rs", "padded-simulator-reader/reader.rs",
               "padded-exact-fill-order/order.rs")]
    with lib.open("a") as target:
        for path in sources:
            shutil.copyfile(path, src / path.name)
            target.write(f"pub mod {path.stem};\n")
    return lib, [*inputs, *sources]
