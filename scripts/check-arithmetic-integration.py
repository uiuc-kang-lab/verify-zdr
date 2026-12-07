#!/usr/bin/env python3
"""Compare the integrated decoder against a captured, pre-integration binary.

This host-only test intentionally persists public inputs/logits. It is a numerical
and performance regression check, not a proof or a confidential serving path.
The full Transformers reference and long-context gates remain separate.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import platform
import re
import statistics
import subprocess
import time

import numpy as np

from qwen_provenance import file_sha256, require_same_assets, verify_assets

ROOT = Path(__file__).resolve().parents[1]
ATOL, RTOL = 0.002, 0.0002
VOCAB = 151936


def source_guard() -> dict:
    """Catch reviewed bypass patterns; deliberately not a parser or effect proof."""
    checked = {}
    for name in ("decoder.rs", "weights.rs", "transformer.rs",
                 "attention_kernels.rs", "decoder_attention.rs", "decoder_cache.rs",
                 "output.rs", "rope.rs"):
        path = ROOT / "src" / name
        source = path.read_text()
        source = re.split(r"(?m)^#\[cfg\(test\)\]", source, maxsplit=1)[0]
        # Only inspect code before end-of-line comments. Full syntax/call-graph
        # and transitive coverage must come from the verifier and code review.
        code = "\n".join(line.split("//", 1)[0] for line in source.splitlines())
        if re.search(r"\blibm\s*::", code):
            raise RuntimeError(f"runtime libm bypass in src/{name}")
        if re.search(r"\.\s*(max|min|total_cmp|is_sign_positive|is_sign_negative)\s*\(", code):
            raise RuntimeError(f"unreviewed float selection/bit observer in src/{name}")
        checked[f"src/{name}"] = file_sha256(path)
    return {
        "files_sha256": checked,
        "scope": "Targeted lexical guard on validation-time source files against runtime libm and selected float-method bypasses; not an exhaustive audit or an attested link between these files and the candidate executable.",
    }


def run(binary: Path, weights: Path, inputs: Path, destination: Path) -> dict:
    destination.mkdir(parents=True, exist_ok=True)
    (destination / "0.f32").unlink(missing_ok=True)
    command = [str(binary), str(weights), str(inputs), str(destination)]
    started = time.monotonic()
    result = subprocess.run(command, text=True, capture_output=True, check=True)
    elapsed = time.monotonic() - started
    timings = re.findall(r"case (\d+): (\d+) tokens in ([0-9.]+)s", result.stderr)
    if len(timings) != 1 or timings[0][0] != "0":
        raise RuntimeError(f"expected exactly one decoder timing: {result.stderr!r}")
    return {
        "command": command,
        "wall_seconds_including_weight_load_and_output_io": elapsed,
        "decoder_seconds_rounded_by_harness": float(timings[0][2]),
        "tokens": int(timings[0][1]),
        "output_sha256": file_sha256(destination / "0.f32"),
        "stderr": result.stderr,
    }


def compare_long_context(args, baseline: Path, candidate: Path, out: Path,
                         receipt: dict, guard: dict, provenance: dict) -> None:
    """Measure the preserved binary on exactly the final candidate's fixture."""
    report_path = args.long_context_report.resolve(strict=True)
    candidate_report = json.loads(report_path.read_text())
    if candidate_report.get("passed") is not True:
        raise RuntimeError("candidate long-context reference comparison must pass first")
    require_same_assets(candidate_report["provenance"], provenance)
    if candidate_report["provenance"]["executable"]["sha256"] != file_sha256(candidate):
        raise RuntimeError("long-context report describes a different candidate executable")
    fixture = report_path.parent
    candidate_file = fixture / "rust/0.f32"
    if file_sha256(candidate_file) != candidate_report.get("rust_output_sha256"):
        raise RuntimeError("candidate logits do not match the successful long-context report")
    if file_sha256(fixture / "reference.f32") != candidate_report.get("reference_output_sha256"):
        raise RuntimeError("reference logits do not match the successful long-context report")
    inputs, positions = fixture / "inputs.txt", fixture / "positions.txt"
    info = candidate_report["reference"]
    for path, field in ((inputs, "inputs_sha256"), (positions, "positions_sha256")):
        if file_sha256(path) != info[field]:
            raise RuntimeError(f"long-context fixture changed: {path.name}")
    selected = list(map(int, positions.read_text().split()))
    if selected != info["positions"] or len(inputs.read_text().split()) != info["tokens"]:
        raise RuntimeError("long-context fixture dimensions disagree with report")
    previous_measurement = None
    if args.reuse_long_context_baseline is not None:
        saved_path = args.reuse_long_context_baseline.resolve(strict=True)
        saved = json.loads(saved_path.read_text())
        if saved.get("passed") is not True:
            raise RuntimeError("saved long-context comparison must have passed")
        require_same_assets(saved["provenance"], provenance)
        if saved["baseline_capture"]["qwen_logits"] != receipt["qwen_logits"]:
            raise RuntimeError("saved long-context measurement used a different baseline executable")
        if saved["input_sha256"] != file_sha256(inputs) or saved["positions_sha256"] != file_sha256(positions):
            raise RuntimeError("saved long-context baseline used a different fixture")
        command = saved["baseline_command"]
        baseline_file = Path(command[3]) / "0.f32"
        if file_sha256(baseline_file) != saved["baseline_output_sha256"]:
            raise RuntimeError("saved baseline logits changed")
        baseline_resources = saved["baseline_resources"]
        previous_measurement = {
            "comparison_report_sha256": file_sha256(saved_path),
            "candidate_report_sha256": saved["candidate_report_sha256"],
            "candidate_resources": saved["candidate_resources"],
            "candidate_output_sha256": saved["candidate_output_sha256"],
            "candidate_executable": saved["candidate_test_provenance"]["executable"],
            "candidate_over_baseline_elapsed_ratio": saved["candidate_over_baseline_elapsed_ratio"],
        }
    else:
        baseline_out = out / "baseline"
        baseline_out.mkdir(parents=True, exist_ok=True)
        (baseline_out / "0.f32").unlink(missing_ok=True)
        command = [str(baseline / "qwen_logits"), str(ROOT / ".tools/qwen3/weights.f32"),
                   str(inputs), str(baseline_out), str(positions)]
        started = time.monotonic()
        process = subprocess.Popen(command)
        _, status, usage = os.wait4(process.pid, 0)
        process.returncode = os.waitstatus_to_exitcode(status)
        baseline_resources = {
            "elapsed_seconds": time.monotonic() - started,
            "peak_rss_bytes": int(usage.ru_maxrss if platform.system() == "Darwin" else usage.ru_maxrss * 1024),
            "user_cpu_seconds": usage.ru_utime,
            "system_cpu_seconds": usage.ru_stime,
        }
        if process.returncode:
            raise subprocess.CalledProcessError(process.returncode, command)
        baseline_file = baseline_out / "0.f32"
    shape = (len(selected), VOCAB)
    expected = np.fromfile(baseline_file, dtype="<f4").reshape(shape)
    actual = np.fromfile(candidate_file, dtype="<f4").reshape(shape)
    difference = np.abs(actual - expected)
    finite = bool(np.isfinite(expected).all() and np.isfinite(actual).all())
    close = finite and bool((difference <= ATOL + RTOL * np.abs(expected)).all())
    top1_equal = bool(np.array_equal(actual.argmax(-1), expected.argmax(-1)))
    candidate_resources = candidate_report["rust_process"]
    report = {
        "passed": close and top1_equal,
        "scope": "One sequential candidate/baseline long-context sample with the same public input and selected logit rows. Not a controlled performance study or a proof of numerical correctness.",
        "platform": platform.platform(), "provenance": provenance, "source_guard": guard,
        "baseline_capture": receipt, "baseline_command": command,
        "candidate_report_sha256": file_sha256(report_path),
        "candidate_test_provenance": candidate_report["provenance"],
        "input_sha256": file_sha256(inputs), "positions_sha256": file_sha256(positions),
        "tokens": info["tokens"], "selected_positions": selected,
        "baseline_output_sha256": file_sha256(baseline_file),
        "candidate_output_sha256": file_sha256(candidate_file),
        "baseline_resources": baseline_resources, "candidate_resources": candidate_resources,
        "previous_candidate_measurement": previous_measurement,
        "candidate_over_baseline_elapsed_ratio": candidate_resources["elapsed_seconds"] / baseline_resources["elapsed_seconds"],
        "atol": ATOL, "rtol": RTOL, "finite": finite,
        "all_logits_within_tolerance": close, "all_top1_equal": top1_equal,
        "max_abs_error": float(difference.max()), "rmse": float(np.sqrt(np.mean(difference ** 2))),
        "timing_caveat": "Sequential samples on a shared host; baseline may be reused from the identified earlier measurement. Runtime includes weight loading/output; resource counters are per child. Repeated alternating samples are needed to characterize overhead reliably.",
    }
    (out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({key: report[key] for key in ("passed", "tokens", "max_abs_error",
        "baseline_resources", "candidate_resources", "candidate_over_baseline_elapsed_ratio")}, indent=2))
    if not report["passed"]:
        raise SystemExit(f"long-context arithmetic comparison failed: {out / 'report.json'}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline-dir", type=Path, default=ROOT / "target/arithmetic-integration/baseline")
    parser.add_argument("--candidate", type=Path, default=ROOT / "target/release/examples/qwen_logits")
    parser.add_argument("--output", type=Path, default=ROOT / "target/arithmetic-integration/comparison")
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--rerun-baseline", action="store_true", help="Alternate fresh baseline/candidate runs for a more comparable timing sample.")
    parser.add_argument("--long-context-report", type=Path,
                        help="Instead measure the captured baseline on the fixture of an already-passing final candidate long-context report, then compare selected logits and child resources.")
    parser.add_argument("--reuse-long-context-baseline", type=Path,
                        help="Reuse the hash-checked baseline logits and resources from an earlier long-context comparison; preserve its candidate measurement for comparison with a rerun.")
    args = parser.parse_args()
    if args.runs < 1:
        parser.error("--runs must be positive")
    if args.reuse_long_context_baseline is not None and args.long_context_report is None:
        parser.error("--reuse-long-context-baseline requires --long-context-report")
    baseline = args.baseline_dir.resolve(strict=True)
    candidate = args.candidate.resolve(strict=True)
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    report_path = out / "report.json"
    if args.long_context_report is not None and args.long_context_report.resolve() == report_path:
        parser.error("long-context comparison output must differ from its input report directory")
    if args.reuse_long_context_baseline is not None and args.reuse_long_context_baseline.resolve() == report_path:
        parser.error("long-context comparison output must differ from its saved baseline report directory")
    report_path.unlink(missing_ok=True)
    receipt = json.loads((baseline / "captured.json").read_text())
    prior_run = json.loads((baseline / "benchmark.json").read_text())
    inputs = baseline / "inputs.txt"
    old_logits_path = baseline / "logits/0.f32"
    if file_sha256(baseline / "qwen_logits") != receipt["qwen_logits"]["sha256"]:
        raise RuntimeError("captured baseline executable hash mismatch")
    if file_sha256(inputs) != prior_run["input_sha256"] or file_sha256(old_logits_path) != prior_run["output_sha256"]:
        raise RuntimeError("captured baseline input/output hash mismatch")
    cases = [line.split() for line in inputs.read_text().splitlines()]
    if len(cases) != 1 or not cases[0]:
        raise RuntimeError("baseline fixture must contain one nonempty public token sequence")
    tokens = len(cases[0])
    expected = np.fromfile(old_logits_path, dtype="<f4")
    if expected.size != tokens * VOCAB or not np.isfinite(expected).all():
        raise RuntimeError("baseline logits have invalid dimensions or nonfinite values")
    expected = expected.reshape(tokens, VOCAB)
    guard = source_guard()
    provenance = verify_assets(candidate)
    if args.long_context_report is not None:
        compare_long_context(args, baseline, candidate, out, receipt, guard, provenance)
        return
    weights = ROOT / ".tools/qwen3/weights.f32"
    measurements, baseline_measurements, comparisons = [], [], []
    for index in range(args.runs):
        # Alternating order limits a systematic first/second-run cache advantage.
        order = ("baseline", "candidate") if index % 2 == 0 else ("candidate", "baseline")
        for which in order:
            if which == "baseline":
                if not args.rerun_baseline:
                    continue
                destination = out / f"baseline-{index}"
                measurement = run(baseline / "qwen_logits", weights, inputs, destination)
                if measurement["output_sha256"] != prior_run["output_sha256"]:
                    raise RuntimeError("baseline changed its own results on rerun")
                baseline_measurements.append(measurement)
            else:
                destination = out / f"candidate-{index}"
                measurements.append(run(candidate, weights, inputs, destination))
                actual = np.fromfile(destination / "0.f32", dtype="<f4")
                if actual.size != expected.size:
                    raise RuntimeError("candidate logits have invalid dimensions")
                actual = actual.reshape(expected.shape)
                difference = np.abs(actual - expected)
                finite = bool(np.isfinite(actual).all())
                comparisons.append({
                    "finite": finite,
                    "all_logits_within_tolerance": finite and bool((difference <= ATOL + RTOL * np.abs(expected)).all()),
                    "all_top1_equal": bool(np.array_equal(actual.argmax(-1), expected.argmax(-1))),
                    "max_abs_error": float(difference.max()),
                    "rmse": float(np.sqrt(np.mean(difference**2))),
                    "bit_identical": measurements[-1]["output_sha256"] == prior_run["output_sha256"],
                })
    deterministic = len({item["output_sha256"] for item in measurements}) == 1
    passed = deterministic and all(item["all_logits_within_tolerance"] and item["all_top1_equal"] for item in comparisons)
    old_seconds = [item["decoder_seconds_rounded_by_harness"] for item in baseline_measurements]
    if not old_seconds:
        match = re.search(r"case 0: \d+ tokens in ([0-9.]+)s", prior_run["stderr"])
        if match:
            old_seconds.append(float(match[1]))
    new_seconds = [item["decoder_seconds_rounded_by_harness"] for item in measurements]
    baseline_median = statistics.median(old_seconds) if old_seconds else None
    candidate_median = statistics.median(new_seconds)
    report = {
        "passed": passed,
        "scope": "One public token sequence; same-model numerical comparison and sampled wall-clock timing. Not a reference-model correctness proof, full performance characterization, or noninterference proof.",
        "platform": platform.platform(),
        "provenance": provenance,
        "source_guard": guard,
        "baseline_capture": receipt,
        "baseline_capture_sha256": file_sha256(baseline / "captured.json"),
        "input_sha256": file_sha256(inputs),
        "tokens": tokens,
        "atol": ATOL,
        "rtol": RTOL,
        "candidate_runs_bit_identical": deterministic,
        "baseline_measurements": baseline_measurements,
        "candidate_measurements": measurements,
        "comparisons": comparisons,
        "baseline_decoder_median_seconds": baseline_median,
        "candidate_decoder_median_seconds": candidate_median,
        "candidate_over_baseline_decoder_ratio": candidate_median / baseline_median if baseline_median else None,
        "timing_caveat": "Harness rounds decoder times to 0.01 seconds. No performance threshold is enforced; report individual runs and do not infer speedup from a single sample.",
    }
    report_path.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({key: report[key] for key in ("passed", "tokens", "comparisons", "candidate_over_baseline_decoder_ratio")}, indent=2))
    if not passed:
        raise SystemExit(f"arithmetic integration comparison failed: {report_path}")


if __name__ == "__main__":
    main()
