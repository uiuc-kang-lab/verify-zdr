#!/usr/bin/env python3
"""Replay the response-copy footprint lemma against the archived ARM64 machine results."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PINS = {
    "response-record-evidence.json": "70cf64007f2ebf5f3ef976b84195a61afa3896979bcec602b7d3faa11494eb98",
    "transport-seal-evidence.json": "249430051600fa80c856bdedd20c40023868860d1933054e90cdb5c7c26b98f0",
    "response-frame-evidence.json": "1b13f95ea3a9165e6170e6e20d34285c2bfa49b545ba166ce2b8f5c3d928843d",
    "service_transport_handoff_evidence.json": "1294ac78ee54c970d1b2076e3835106ddbd68d521a3d8b45b0ef58e6f9ada933",
}
HEADER = "proof/ideal-attestation/public_response_header_evidence.json"
HEADER_PIN = "5d010951f8ac745daaaabc309b717f06d265451a506dfe40abfc3932b58a6c20"
ARTICLES = ("footprint.rs", "selector.rs")
EXPECTED = 7
NATIVE = "Six public length cases passed"
RUSTC_PIN = "5073422953727c9427a76b7fce03aa9404da46315e5a1e4965389512a41e8db0"
VSTD_PIN = "9a429a0f60ef6cbf459217d30f79a8b34be946cae6870c485f47d1ac4d387d2b"
CONTROLS = (
    ("omit_full_coverage", "footprint.rs", "equal_due_size",
     "confined(y, b, b + right), covered(y, b, b + right),", "confined(y, b, b + right),"),
    ("omit_equal_footprints", "footprint.rs", "equal_due_size", "        same_footprint(x, y),\n", ""),
    ("emit_after_stop", "selector.rs", "Extent::finish",
     "if matches!(event, WindowEnd::Stopped) { return None; }", ""),
    ("lose_earlier_endpoint", "selector.rs", "Extent::observe", "if hi > end { hi } else { end }", "end"),
)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def pinned(path, digest):
    data = path.read_bytes()
    require(sha(data) == digest, f"unexpected SHA-256 for {path}")
    return json.loads(data)


def obligations(results, names):
    for name in names:
        expected = "sat" if name.endswith(".reachable") else "unsat"
        require(results[name] == expected, f"different machine result for {name}")


def machine_records(root):
    folder = root / "proof/model-decoder"
    docs = {name: pinned(folder / name, digest) for name, digest in PINS.items()}
    record = docs["response-record-evidence.json"]
    seal = docs["transport-seal-evidence.json"]
    frame = docs["response-frame-evidence.json"]
    handoff = docs["service_transport_handoff_evidence.json"]
    for name in ("response-record-evidence.json", "transport-seal-evidence.json", "response-frame-evidence.json"):
        require(handoff["predecessor_sha256"][name] == PINS[name], f"different handoff input {name}")
    require(frame["common_machine_replay"]["response_proof_sha256"] == PINS["response-record-evidence.json"]
            and seal["source_inputs_sha256"]["proof/model-decoder/response-record-evidence.json"] ==
            PINS["response-record-evidence.json"], "different response record")

    keys = (
        (record, "machine", "machine_report_sha256", "record_report_sha256"),
        (seal, "same_image_replay", "static_report_sha256", "seal_report_sha256"),
        (frame, "common_machine_replay", "machine_report_sha256", "response_frame_sha256"),
    )
    profiles = {}
    for profile in ("original", "framed"):
        row = handoff["profiles"][profile]
        digest = row["elf_sha256"]
        result = {"elf_sha256": digest}
        for doc, common, report_key, handoff_key in keys:
            image = doc["images"][profile]
            require(image["elf_sha256"] == digest, f"different {profile} ELF")
            # Each archived machine checker printed exactly this JSON, including the trailing newline.
            report = {"elf_sha256": digest, **doc[common]}
            raw = (json.dumps(report, indent=2) + "\n").encode()
            result[handoff_key] = sha(raw)
            require(result[handoff_key] == image[report_key] == row[handoff_key],
                    f"unmatched {profile} {common} static report")
        profiles[profile] = result

    layout = seal["same_image_replay"]["linked_layout"]
    require(handoff["abi"]["public_response_seal"] == layout["aead_noise_encrypt"]["pc"]
            and handoff["abi"]["sent_response_wire_bytes"] == [26, 61466], "different selected seal or size range")
    response_results = record["machine"]["solver_results"]
    obligations(response_results, ("record_complete.length", "record_cancelled.length", "record_failed.length",
                                   "record_rejected.length", "record_overcount.length", "seal_arguments.abi", "seal_length_exact.route"))
    results = seal["same_image_replay"]["results"]
    phases = ("small_0", "small_1", "small_4", "small_8", "small_16", "small_33", "small_65", "small_97",
              "start_loop", "start_tail", "step_repeat", "step_exit", "tail")
    for phase in phases:
        obligations(results, (phase + "." + k for k in ("reachable", "route", "bounds", "covered")))
    obligations(results, ("start_loop.invariant", "start_tail.invariant", "step_repeat.invariant",
                          "step_exit.invariant", "step_repeat.progress", "step_exit.progress",
                          "copy_plaintext.arguments", "tag_and_return.returned"))
    obligations(frame["common_machine_replay"]["proof_results"], ("response_frame.arguments", "service_error_no_frame.route",
                                                                "build_header.bytes", "header_send.args"))

    # Pin the source of the decoded machine predicates and the shared ELF mapping reader used below.
    files = {}
    for doc, input_key, names in (
        (seal, "source_inputs_sha256", ("proof/model-decoder/transport_memcpy.py",
             "proof/model-decoder/transport_seal_state.py", "proof/model-decoder/check_transport_seal.py",
             "proof/native-wipe/elf.py")),
        (record, "checked_files_sha256", ("proof/model-decoder/check_response_record.py",)),
        (frame, "source_inputs_sha256", ("proof/model-decoder/check_response_frame.py",)),
        (handoff, "source_inputs_sha256", ("proof/model-decoder/check_service_transport_handoff.py",
             "proof/model-decoder/service_transport_handoff.py")),
    ):
        for name in names:
            files[name] = sha((root / name).read_bytes())
            require(files[name] == doc[input_key][name], f"different machine checker source {name}")
    return profiles, {name: layout[name] for name in ("aead_noise_encrypt", "memcpy")}, files


def direct_bindings(root, profiles, layout, paths):
    if not paths:
        return {}
    spec = importlib.util.spec_from_file_location("response_elf", root / "proof/native-wipe/elf.py")
    elf = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(elf)
    known = {row["elf_sha256"]: name for name, row in profiles.items()}
    bound = {}
    for path in paths:
        data = path.read_bytes()
        full = sha(data)
        require(full in known, f"{path} differs from both pinned ELF files")
        for entry in layout.values():
            code = elf._linked_data(data, int(entry["pc"], 16), entry["bytes"], 5)
            require(sha(code) == entry["sha256"], f"different linked {entry['symbol']}")
        bound[known[full]] = full
    return bound


def verify(program, rustc):
    flags = [program, "--crate-type", "lib", "--triggers-mode", "silent"]
    with tempfile.TemporaryDirectory(prefix="response-seal-footprint-") as tmp:
        work = Path(tmp)
        for name in ARTICLES:
            shutil.copyfile(HERE / name, work / name)
        root = work / "footprint.rs"
        good = subprocess.run([*flags, "--no-cheating", root], cwd=work, capture_output=True, text=True, check=True)
        require(re.findall(r"^verification results:: (\d+) verified, 0 errors$", good.stdout + good.stderr, re.M)
                == [str(EXPECTED)], "incomplete footprint proof")
        # Compile the same source under ordinary Rust erasure and exercise its public interface.
        native = [rustc, "--edition=2021", "-L", f"dependency={program.parent}"]
        subprocess.run([*native, "--extern", f"vstd={program.parent / 'libvstd.rlib'}",
                        "--crate-type=rlib", root], cwd=work, check=True)
        binary = work / "vectors"
        subprocess.run([*native, "--extern", f"footprint={work / 'libfootprint.rlib'}",
                        HERE / "vectors.rs", "-o", binary], cwd=work, check=True)
        require(subprocess.check_output([binary], cwd=work, text=True).strip() == NATIVE,
                "different ordinary Rust vector results")
        for label, file, method, old, new in CONTROLS:
            target = work / file
            source = (HERE / file).read_text()
            require(source.count(old) == 1, f"ambiguous control {label}")
            target.write_text(source.replace(old, new))
            module = ["--verify-root"] if file == "footprint.rs" else ["--verify-only-module", Path(file).stem]
            try:
                bad = subprocess.run([*flags, *module, "--verify-function", method, root],
                                     cwd=work, capture_output=True, text=True)
            finally:
                target.write_text(source)
            output = bad.stdout + bad.stderr
            expected_failure = re.search(r"^error: (postcondition not satisfied|assertion failed|precondition not satisfied)$",
                                         output, re.M)
            require(bad.returncode and expected_failure and file + ":" in output
                    and re.search(r"^verification results:: \d+ verified, [1-9]\d* errors?", output, re.M)
                    and not re.search(r"timed? ?out|timeout|resource limit|error\[E", output, re.I),
                    f"unexpected negative control outcome for {label}\n{output}")
    return {"verified": EXPECTED, "native_execution": NATIVE, "rejected_changes": sorted(row[0] for row in CONTROLS)}


def replay(root, program, paths):
    tools = {**pinned(root / HEADER, HEADER_PIN)["tools_sha256"], "libvstd.rlib": VSTD_PIN}
    for tool, digest in tools.items():
        require(sha((program.parent / tool).read_bytes()) == digest, f"different verifier tool {tool}")
    rustc = Path(subprocess.check_output(["rustup", "which", "rustc"], text=True).strip())
    require(sha(rustc.read_bytes()) == RUSTC_PIN, "different ordinary Rust compiler")
    profiles, layout, files = machine_records(root)
    bound = direct_bindings(root, profiles, layout, paths)
    result = {
        **verify(program, rustc), "profiles": profiles, "machine_sources_sha256": files,
        "machine_receipts_sha256": PINS, "header_receipt_sha256": HEADER_PIN,
        "linked_code_sha256": {name: data["sha256"] for name, data in layout.items()},
        "tools_sha256": {**tools, "rustc": RUSTC_PIN},
        "source_sha256": {name: sha((HERE / name).read_bytes()) for name in ("check.py", *ARTICLES, "vectors.rs")},
    }
    if bound:
        result["directly_rebound_elf_sha256"] = bound
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-root", type=Path, default=Path.cwd(), help="repository root (default: current directory)")
    parser.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS"))
    parser.add_argument("--elf", action="append", type=Path, default=[],
                        help="also check local service ELF bytes against a pinned profile (repeatable)")
    args = parser.parse_args()
    if args.verus is None:
        parser.error("source scripts/env.sh or use --verus")
    print(json.dumps(replay(args.source_root.resolve(), args.verus.resolve(), args.elf), indent=2, sort_keys=True))
