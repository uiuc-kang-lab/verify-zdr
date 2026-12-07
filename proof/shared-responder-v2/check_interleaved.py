#!/usr/bin/env python3
"""Replay the V2 whole-run bound, concrete packet accounting and mixed service schedules."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
IDEAL = HERE.parent / "ideal-attestation"
sys.path.insert(0, str(IDEAL))
import check as base
import check_packet_environment as packets
import check_prelude as prelude

SOURCES = ["interleaved.rs", "forward.rs", "interleaved_game.rs", "scheduled.rs", "interleaved_examples.rs"]
SEALED = IDEAL / "middle_packet_reduction.rs"
PRELUDE = IDEAL / "prelude-evidence.json"
PACKETS = IDEAL / "packet_environment_evidence.json"
PENDING = IDEAL / "coupling-evidence.json"
PINS = {
    SEALED: "c995d879cc888db6bfd84bbaf57f41b9a8365d73913071b252b82731ec6f0386",
    PRELUDE: "2e324fadefef65922ca3d6f885ccdc164a88d836beeda94700ed3f759e207ab5",
    PACKETS: "c71668c3cace4b854262d9f3d526e0bc900fd3e924b7e9f16ed989bb9cf03670",
    PENDING: "d461abfb80d79fd0fa5cb45bebcaecdb0258990632bbb5d0bf19ebbf7efa137f",
}

CONTROLS = {
    "ignore_reached_responder_discrepancy": ("interleaved.rs", "=> Some(Charge::Responder),", "=> None,"),
    "ignore_private_connection_notifications": ("interleaved.rs",
        "lv==rv && connections::<P>(notify,l,h,ln,lv)==connections::<P>(notify,r,h,rn,rv)", "lv==rv"),
    "drop_private_delivery_discrepancy": ("interleaved.rs", "=> Some(Charge::Private),", "=> None,"),
    "discard_observer_tape_at_setup": ("interleaved_game.rs", "tape:t.tape,state:(r,(m,init(z),n),k)",
        "tape:Seq::empty(),state:(r,(m,init(z),n),k)"),
    "drop_packet_game_cost": ("interleaved_game.rs", "x<=y+l+eps+r &&", "x<=y+l+r &&"),
    "replace_ideal_trial_law_with_weight": ("interleaved_game.rs",
        "identical_law(pushforward(right,|p| ltrial(p)),ideal_trials)", "weight(right)==weight(ideal_trials)"),
    "fail_to_count_packet_submission": ("interleaved_game.rs", "(p,next,Route::Packet(v),0,1)",
        "(p,next,Route::Packet(v),0,0)"),
    "substitute_epoch_for_application_command": ("scheduled.rs", "&mut g.inner,cmd,data,0",
        "&mut g.inner,Command::Epoch,data,0"),
    "retain_consumed_packet_words": ("scheduled.rs", "if used>=available {0} else {available-used}", "available as int"),
}


def run(args, work, timeout=120):
    result = subprocess.run(args, cwd=work, text=True, capture_output=True, timeout=timeout)
    if result.returncode:
        raise ValueError(f"{Path(args[0]).name} failed\n" + result.stdout[-1000:] + result.stderr[-3500:])
    return result.stdout.strip()


def source_tree(directory):
    manifest = {str(p.relative_to(directory)): base.sha(p) for p in sorted(directory.rglob("*")) if p.is_file()}
    return hashlib.sha256(json.dumps(manifest, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def stage(work):
    for p, pin in PINS.items():
        packets.checked(p, pin)
    packet, prefix, pending = (json.loads(p.read_bytes()) for p in (PACKETS, PRELUDE, PENDING))
    for name, pin in packet["inputs_sha256"].items():
        packets.checked(ROOT / name, pin)
    for name, pin in pending["inputs_sha256"].items():
        packets.checked(ROOT / name, pin)
    for path in (prelude.TEMPLATE, prelude.SOURCE, prelude.VECTORS, Path(prelude.__file__)):
        packets.checked(path, prefix["source_sha256"][path.name])
    _, _, prefix_digest = prelude.stage(work)
    if prefix_digest != prefix["production_prefix_sha256"]:
        raise ValueError("different measured service prefix")
    staged = work / "query_driver.rs"
    packets.stage_driver(staged)
    packets.checked(staged, packet["staged_driver_sha256"])
    text = SEALED.read_text()
    start, stop = "pub struct Seed<G>", "// Executable local algorithms"
    if text.count(start) != 1 or text.count(stop) != 1 or text.index(stop) <= text.index(start):
        raise ValueError("ambiguous boundaries of sealed packet port")
    source = work / "sealed.rs"
    source.write_text("verus! {\n" + text[text.index(start):text.index(stop)] + "}\n")
    os.environ["V2_SEALED_SOURCE"] = str(source)
    return packet, prefix


def mutations(flags, work):
    # Preserve the import layout, using real dependencies for every mutant.
    (work / "tee").symlink_to(ROOT / "tee", target_is_directory=True)
    module = work / "proof" / HERE.name
    module.mkdir(parents=True)
    (module.parent / IDEAL.name).symlink_to(IDEAL, target_is_directory=True)
    for name in SOURCES:
        shutil.copyfile(HERE / name, module / name)
    failures = {}
    for label, (name, before, after) in CONTROLS.items():
        original = (HERE / name).read_text()
        target = module / name
        target.write_text(packets.replace_once(original, before, after))
        status, log = base.checked([*flags, module / "interleaved.rs"], work)
        fail = re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied|requires not satisfied)$", log, re.M)
        if (not status or not fail or not re.search(rf"{re.escape(name)}:\d+:\d+", log)
                or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", log)
                or re.search(r"error\[E|timed? ?out|resource limit|rlimit|internal error", log, re.I)):
            raise ValueError(f"missing verification rejection for {label}\n{log[-2300:]}")
        failures[label] = fail[1]
        target.write_text(original)
    return failures


def vectors(rustc, tool_dir, work):
    # The worker harness uses ordinary Rust macro erasure for its primitive
    # provider. Link the actual Verus-compiled driver/router into the fixture.
    library = ["-L", f"dependency={tool_dir}"]
    run([rustc, "--edition=2021", "--crate-type", "lib", "--crate-name", "test_boundary",
         *library, "--extern", f"vstd={tool_dir}/libvstd.rlib", "--out-dir", work, work / "src/lib.rs"], work)
    binary = work / "mixed-vectors"
    run([rustc, "--edition=2021", *library, "-L", f"dependency={work}",
         "--extern", f"query_driver={work}/libquery_driver.rlib",
         "--extern", f"v2_mixed={work}/libv2_mixed.rlib",
         "--extern", f"verus_builtin={tool_dir}/libverus_builtin.rlib",
         "--extern", f"confined_boundary={work}/libtest_boundary.rlib", HERE / "interleaved_vectors.rs",
         "-o", binary], work)
    output = run([binary], work, timeout=60)
    expected = "6 paired runs, 2486 matched service observations, 71 matched scheduler observations"
    if output != expected:
        raise ValueError("different mixed execution coverage: " + output)
    return output


def verify(work):
    packet, prefix = stage(work)
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    rustc = Path(run(["rustup", "which", "rustc"], work)).resolve()
    for name, pin in prefix["tools_sha256"].items():
        packets.checked(verus.parent / name, pin)
    if not packet["tools_sha256"].items() <= prefix["tools_sha256"].items():
        raise ValueError("different tools in predecessor receipts")
    packets.checked(rustc, prefix["rustc_sha256"])
    flags = [verus, "--no-cheating", "--crate-type", "lib", "--rlimit", "60", "--num-threads", "4",
             "--triggers-mode", "silent", "--out-dir", work, "-L", f"dependency={work}"]
    imports, counts = [], {}
    for name, path in [("confined_boundary", work / "src/lib.rs"), ("query_driver", work / "query_driver.rs")]:
        fact = work / (name + ".vir")
        counts[name] = base.strict([*flags, "--crate-name", name, "--export", fact, "--compile", path], work)
        imports += ["--import", f"{name}={fact}", "--extern", f"{name}={work}/lib{name}.rlib"]
    if counts != {"confined_boundary": prefix["combined_boundary_verified"], "query_driver": packet["strict_verified"]["query_driver"]}:
        raise ValueError("different predecessor coverage")
    article = [*flags, *imports, "--crate-name", "v2_mixed"]
    counts["interleaved"] = base.strict([*article, "--compile", HERE / "interleaved.rs"], work)
    runtime = vectors(rustc, verus.parent, work)
    controls = mutations(article, work)
    inputs = [HERE / p for p in SOURCES + ["interleaved_vectors.rs", "check_interleaved.py"]]
    return {
        "strict_verified": counts, "mixed_execution": runtime, "semantic_controls": controls,
        "inputs_sha256": {str(p.relative_to(ROOT)):base.sha(p) for p in [*inputs, *PINS]},
        "boundary_source_tree_sha256": source_tree(base.BOUNDARY),
        "staged_boundary_source_tree_sha256": source_tree(work / "src"),
        "production_prefix_sha256": prefix["production_prefix_sha256"],
        "staged_driver_sha256": base.sha(work / "query_driver.rs"),
        "sealed_port_source_sha256": base.sha(work / "sealed.rs"),
        "tools_sha256": prefix["tools_sha256"], "rustc_sha256": base.sha(rustc),
        "scope": "Finite shared-responder application bound with full trial marginal premises, two first-discrepancy terms and one shared-bit advantage. Worker and packet fixtures use test providers. Release correspondence, permitted challenger setup and numerical bounds remain open.",
    }


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(verify(Path(tmp)), indent=2, sort_keys=True))
