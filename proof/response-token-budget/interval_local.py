"""Exercise two addressed responses, an adaptive read and a cross-socket private delivery."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import poll_local as polls

HERE = Path(__file__).resolve().parent
PARENT_SHA = "3189059243be33a6ca9781b697b1a0881ddd6f0396f662b74588d39108ed40c6"
MARK = "Public history selected both stock-ceiling application reads"


def run(work, weights):
    parent_file = HERE / "poll_local-evidence.json"
    polls.require_files(HERE, {parent_file.name: PARENT_SHA})
    prior = json.loads(parent_file.read_bytes())
    polls.require_files(HERE, prior["source_sha256"])
    modules = ("interval_policy", "fair_word", "fair_cursor", "public_sizing_driver",
               "signaled_sizing", "recorded_world", "mixed_sizing", "mixed_frame_host", "lazy_sizing")
    fixtures = {"interval_local.rs.in": "profiled_sessions.rs", "signaled_local.rs.in": "signaled_sessions.rs",
                "mixed_local.rs.in": "mixed_sessions.rs", "storage_local.rs.in": "storage_sessions.rs"}
    cargo, _ = polls.stage(work, weights)
    sources = [HERE / (name + ".rs") for name in modules]
    inputs = [Path(__file__).resolve(), *sources, *(HERE / name for name in fixtures)]
    pins = {p.name: polls.sha(p) for p in inputs}
    polls.require_files(cargo, prior["generated_sha256"])
    package = cargo / "response_token_budget"
    with (package / "Cargo.toml").open("a") as manifest:
        manifest.write('joint_environment={path="../joint_environment"}\n')
    for source in sources:
        shutil.copyfile(source, package / source.name)
    with (package / "lib.rs").open("a") as lib:
        lib.write("".join(f"pub mod {module};\n" for module in modules))
    for local, dest in fixtures.items():
        shutil.copyfile(HERE / local, cargo / dest)
    edit = polls.local.profiled.vectors.checked_once
    common = cargo / "profiled_common.rs"
    common.write_text(edit(common.read_text(), "&1u32.to_be_bytes(), text", "&2u32.to_be_bytes(), text"))
    for mode in ("real", "comparison"):
        arm = cargo / f"profiled_{mode}_arm.rs"
        original = arm.read_text()
        text = edit(original, "    mut d: Deployment,", "    mut d: Deployment,\n    case: Case,")
        cases = " ".join(f"Case::{case} => exercise_{fixture}!({mode},app,journal,deadlines,audit,sinks),"
                         for case, fixture in (("Registered", "interval"), ("Signaled", "signaled"), ("Mixed", "mixed")))
        anchor = f"exercise_poll!({mode},app,journal,deadlines,watches,audit,sinks,flights,requests)"
        text = edit(text, anchor, "match case { " + cases + " }")
        # Run each direct or recorded four-byte read on its own two-seat application.
        header = edit(original, "pub(super) fn run(", "pub(super) fn header(")
        header_type = "HeaderSource" if mode == "real" else "u16"
        header = edit(header, "    mut d: Deployment,", f"    mut d: Deployment,\n    word: {header_type},")
        header = edit(header, ") -> Transcript {", ") -> HeaderTrial {")
        text += edit(header, anchor, f"exercise_direct_header!({mode},word,app,journal,deadlines,audit,sinks)")
        if mode == "real":
            quiet = edit(original, "pub(super) fn run(", "pub(super) fn nonpublication(")
            quiet = edit(quiet, "    mut d: Deployment,", "    mut d: Deployment,\n    expected: &[u8],")
            quiet = edit(quiet, ") -> Transcript {", ") {")
            text += edit(quiet, anchor, "exercise_nonpublication!(app,journal,deadlines,audit,sinks,expected)")
        if mode == "comparison":
            # Each strategy gets the unchanged two-seat setup and fresh session/journal objects.
            extra = edit(original, "pub(super) fn run(", "pub(super) fn storage(")
            extra = edit(extra, "    mut d: Deployment,", "    mut d: Deployment,\n    strategy: StorageMode,")
            extra = edit(extra, ") -> Transcript {", ") -> StorageTrace {")
            text += edit(extra, anchor, "exercise_storage!(strategy,app,journal,audit,sinks)")
        arm.write_text(text)
    main = cargo / "main.rs"
    main.write_text(edit(main.read_text(), polls.MARK, MARK))
    metadata = subprocess.check_output(["cargo", "metadata", "--offline", "--format-version=1"],
                                       cwd=cargo, text=True)
    packages = polls.local.profiled.native.previous.matched.selected.registry(cargo / "Cargo.lock")
    inventory = hashlib.sha256(json.dumps(sorted(packages), separators=(",", ":")).encode()).hexdigest()
    if (len(packages), inventory) != (prior["registry_packages"], prior["registry_sha256"]):
        raise ValueError("different offline Cargo registry")
    target_dir = Path(json.loads(metadata)["target_directory"])
    subprocess.run(["cargo", "build", "--release", "--offline", "--locked", "--quiet", "--bin", prior["cargo_target"]],
                   cwd=cargo, check=True)
    lines = subprocess.check_output([target_dir / "release" / prior["cargo_target"], weights], cwd=cargo,
                                    text=True, timeout=600).splitlines()
    pattern = r"interval request_tokens=2 stock_ceiling=256 prefixes=0000,0000001a receipts=4 private_body_bytes=([1-9]\d*) public_words=5,0 cross_polls=empty,delivered driver=stopped fresh_driver=exhausted first_wire_difference=socket0:header_tail:0020/001f"
    signaled_result = ("signaled host=Echo signals=000102,010104,ee private_polls=1,0 "
                       "pending_polls=empty,empty outer_frames=2 receipts=4 private_deliveries=4")
    mixed_result = ("mixed host=FrameReader rows=12 advertised_body_reads=32/31 receipt_lane_bytes=36 "
                    "addressed_poll_row=10 receipts=4 private_deliveries=4")
    storage_result = ("comparison_storage same_public_private_rows=13 draws=7,5 skipped_wire_offer=b6c1 "
                      "stopped=true exhausted=true authenticated_receipts=4 private_deliveries=4")
    direct_result = ("direct_header socket=0 context=1 read=4 cap=61440 ceiling=256 real=32 "
                     "comparison=6:32,36871:32,5:31 published=4 receipts=4 private_body_bytes=6")
    source_result = ("source_recorded header=00000020 unit=true labels=0,65535 matched_wire_returns=9 "
                     "authenticated_receipts=3 private_deliveries=3")
    quiet_result = ("source_nonpublication socket=0 receipt_context=1 disabled_queries=0 quiet_queries=1 "
                    "returned_bytes=0,0 response_frames=0 receipt_frames=0 private_deliveries=0")
    match = re.fullmatch(pattern, lines[0]) if len(lines) == 8 and lines[1:] == [
        signaled_result, mixed_result, storage_result, direct_result, source_result, quiet_result, MARK] else None
    if not match:
        raise ValueError(f"different stock-ceiling session results {lines!r}")
    polls.require_files(HERE, pins)
    polls.require_files(package, {p.name: pins[p.name] for p in sources})
    return {"parent_evidence_sha256": PARENT_SHA, "source_sha256": pins,
            "generated_sha256": {n: polls.sha(cargo / n) for n in (*polls.local.SOURCES, common.name, *fixtures.values())},
            "model_sha256": prior["selected_model_sha256"], "arm_trees_sha256": prior["arm_trees_sha256"],
            "registry_sha256": inventory, "token_ceiling": 256, "request_token_limit": 2,
            "words": [5, 0], "comparison_bits_consumed": [16, 32], "public_read_bytes": [2, 4], "poll_sockets": [1, 0],
            "first_different_wire_return": {"index": 2, "socket": 0, "width": 2, "real": "0020", "comparison": "001f"},
            "sizing_policy": "RegisteredPair", "driver_stop": True, "exhausted_bits_remaining": 3,
            "direct_header_replay": {"socket": 0, "context": 1, "initial_read_bytes": 4, "response_cap": 61440,
                                     "token_ceiling": 256, "source_header_hex": "00000020", "private_body_bytes": 6,
                                     "comparison_headers": [{"word": 6, "hex": "00000020"},
                                                            {"word": 36871, "hex": "00000020"},
                                                            {"word": 5, "hex": "0000001f"}],
                                     "independent_session_setups": 4, "published": 4,
                                     "receipt_checks": 4, "private_deliveries": 4},
            "word_free_source_replay": {"word_free_entry": "mixed_sizing::source_recorded_unit",
                                        "legacy_entry": "mixed_sizing::source_recorded", "legacy_words": [0, 65535],
                                        "independent_session_setups": 3, "host_and_environment": "native test fixtures",
                                        "socket": 0, "receipt_context": 1, "header_hex": "00000020",
                                        "equal_wire_returns_per_arm": 9, "receipt_checks": 3,
                                        "equal_private_deliveries": 3, "private_body_bytes": 6},
            "word_free_nonpublication": {"socket": 0, "receipt_context": 1, "shared_parked_session": True,
                                         "conditions": ["disabled", "enabled with quiet raw route"],
                                         "raw_response_queries": [0, 1], "equal_parked_operand_on_quiet_query": True,
                                         "header_bytes": [0, 0], "response_frames": 0, "receipt_frames": 0,
                                         "private_deliveries": 0},
            "storage_replay": {"arms": ["bounded comparison", "on-demand comparison"],
                               "host_and_environment": "native test fixtures", "equal_public_private_rows": 13,
                               "words": [7, 5], "unrequested_wire_word": 0xb6c1, "bounded_tail_bits": 3,
                               "on_demand_calls": [7, 5, None], "separate_terminal_commands": ["stop", "exhausted"],
                               "receipt_checks": 4, "private_deliveries": 4},
            "mixed_replay": {"host": "FrameReader", "environment": "native test fixture", "mixed_rows": 12,
                             "advertised_body_read_bytes": [32, 31], "receipt_lane_socket": 1,
                             "receipt_lane_bytes": 36, "cross_socket_delivery_row": 10, "receipt_checks": 4,
                             "private_deliveries": 4},
            "signaled_replay": {"host": "Echo", "environment": "native test fixture", "public_signals": ["000102", "010104", "ee"],
                                "private_poll_sockets": [1, 0], "poll_deliveries": [False, False],
                                "enclosing_driver_frames_per_arm": 2, "receipt_checks": 4, "private_deliveries": 4},
            "poll_deliveries": [False, True], "private_body_bytes": int(match[1]), "executions": lines}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights", type=Path, default=polls.local.ROOT / ".tools/qwen3/weights.bf16")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="stock-interval-") as tmp:
        print(json.dumps(run(Path(tmp), args.weights.resolve()), indent=2, sort_keys=True))
