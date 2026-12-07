#!/usr/bin/env python3
"""Require semantic rejection of mutations to the executable tokenizer.

The unchanged tokenizer and every mutant are checked with --no-cheating. The
only additional standard-library premises come from the separately recorded
proof/stdlib crate. Source and table bytes are snapshotted once per invocation;
syntax errors, compiler errors, and timeouts do not count as proof rejection.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
# Each tuple is (file, unique executable-code anchor, replacement).
MUTATIONS = {
    "append-retains-old-output": (
        "tokenizer_core.rs", "output[start + i] = bytes[i];",
        "output[start + i] = output[start + i];",
    ),
    "formatter-omits-current-user": (
        "tokenizer_format.rs", "append(output, &mut used, user.as_bytes())?;",
        "append(output, &mut used, b\"\")?;",
    ),
    "formatter-retains-old-tail": (
        "tokenizer_format.rs", "clear_bytes(output);\n    let result = format_inner",
        "// Mutant retains old output.\n    let result = format_inner",
    ),
    "formatter-retains-partial-error-output": (
        "tokenizer_format.rs", "if result.is_err() { clear_bytes(output); }",
        "// Mutant retains partially formatted output on error.",
    ),
    "bpe-substitutes-byte-token": (
        "tokenizer_bpe.rs", "scratch[i] = word(BYTE_TOKENS, bytes[i] as usize);",
        "scratch[i] = word(BYTE_TOKENS, 0);",
    ),
    "bpe-changes-rank-tie-order": (
        "tokenizer_bpe.rs", "if rank < best_rank {", "if rank <= best_rank {",
    ),
    "bpe-retains-old-output": (
        "tokenizer_bpe.rs", "output[j] = scratch[j];", "output[j] = output[j];",
    ),
    "encoder-retains-old-output-tail": (
        "tokenizer_encode.rs", "clear_words(output);\n    let result = encode_inner",
        "// Mutant retains old output.\n    let result = encode_inner",
    ),
    "encoder-retains-scratch": (
        "tokenizer_encode.rs", "clear_words(scratch);",
        "// Mutant retains request scratch.",
    ),
    "encoder-retains-normalized-input": (
        "tokenizer_encode.rs", "clear_bytes(normalized);",
        "// Mutant retains normalized request bytes.",
    ),
    "encoder-retains-partial-error-output": (
        "tokenizer_encode.rs", "if result.is_err() { clear_words(output); }",
        "// Mutant retains partial tokens on error.",
    ),
    "normalizer-substitutes-current-scalar": (
        "tokenizer_normalization.rs", "chars[at] = cp;", "chars[at] = 0;",
    ),
    "normalizer-reuses-decomposition-scratch": (
        "tokenizer_normalization.rs", "parts[0] = cp;", "parts[0] = parts[0];",
    ),
    "pieces-substitutes-character-category": (
        "tokenizer_pieces.rs", "if kind == 0 { in_ranges(LETTERS, c) }",
        "if kind == 0 { in_ranges(NUMBERS, c) }",
    ),
    "decode-substitutes-current-token": (
        "tokenizer_decode.rs", "let result = decoder.push(tokens[i], tail, skip_special);",
        "let result = decoder.push(0, tail, skip_special);",
    ),
    "decode-retains-output-on-finish-error": (
        "tokenizer_decode.rs", "Err(e) => { clear_bytes(output); Err(e) },",
        "Err(e) => { Err(e) },",
    ),
    "decode-finish-retains-pending-state": (
        "tokenizer_decode.rs", "let count = self.len;\n        self.reset();",
        "let count = self.len;\n        // Mutant retains pending bytes.",
    ),
    "decode-finish-changes-replacement-character": (
        "tokenizer_decode.rs", "let replacement = [0xefu8, 0xbf, 0xbd];",
        "let replacement = [0xefu8, 0xbf, 0xbc];",
    ),
}
SEMANTIC_FAILURES = (
    "postcondition not satisfied", "invariant not satisfied", "assertion failed",
    "precondition not satisfied",
)
SUMMARY = re.compile(r"verification results:: (\d+) verified, (\d+) errors?")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", type=Path,
                        default=ROOT / "target/tokenizer-proof-regressions/receipt.json")
    args = parser.parse_args()
    args.report.unlink(missing_ok=True)
    verifier = os.environ["ZDR_VERUS"]
    environment = os.environ.copy()
    environment["RUST_MIN_STACK"] = "67108864"
    logs = ROOT / "target/tokenizer-proof-regressions"
    logs.mkdir(parents=True, exist_ok=True)

    def run(name, command):
        started = time.monotonic()
        try:
            result = subprocess.run(command, env=environment, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                    timeout=360)
        except subprocess.TimeoutExpired as error:
            (logs / (name + ".log")).write_text(str(error.stdout))
            raise SystemExit(f"{name}: timeout is not proof rejection") from error
        (logs / (name + ".log")).write_text(result.stdout)
        matches = SUMMARY.findall(result.stdout)
        counts = list(map(int, matches[-1])) if matches else None
        record = {"name": name, "exit_code": result.returncode,
                  "seconds": time.monotonic() - started,
                  "verified": counts[0] if counts else None,
                  "errors": counts[1] if counts else None,
                  "log_sha256": digest(logs / (name + ".log"))}
        return result, record

    with tempfile.TemporaryDirectory(prefix="zdr-tokenizer-proofs-") as temp:
        folder = Path(temp)
        (folder / "src").mkdir()
        for source in ROOT.glob("src/tokenizer*.rs"):
            shutil.copy2(source, folder / "src" / source.name)
        shutil.copytree(ROOT / "models/tokenizer", folder / "models/tokenizer")
        shutil.copytree(ROOT / "proof/stdlib", folder / "proof/stdlib")
        harness = '#![no_std]\n#[path="src/tokenizer.rs"] pub mod tokenizer;\n'
        (folder / "tokenizer_harness.rs").write_text(harness)
        originals = {name: (folder / "src" / name).read_text()
                     for name, _, _ in MUTATIONS.values()}
        for name, (file, before, _) in MUTATIONS.items():
            if originals[file].count(before) != 1:
                raise SystemExit(f"{name}: mutation anchor changed")
        inputs = {str(path.relative_to(folder)): digest(path)
                  for path in sorted(folder.rglob("*")) if path.is_file()}
        exports = folder / "exports"
        exports.mkdir()
        shim_command = [verifier, "--crate-name", "tokenizer_std_specs", "--crate-type", "lib",
                        "--export", str(exports / "std.vir"), "--compile", "--out-dir", str(exports),
                        "--triggers-mode", "silent", str(folder / "proof/stdlib/src/lib.rs")]
        shim, shim_record = run("stdlib-premises", shim_command)
        if shim.returncode or shim_record["errors"] != 0:
            raise SystemExit(f"Standard-library premise export failed:\n{shim.stdout}")
        command = [verifier, "--crate-type", "lib", "--no-cheating", "--triggers-mode", "silent",
                   "--import", f"tokenizer_std_specs={exports / 'std.vir'}",
                   "--extern", f"tokenizer_std_specs={exports / 'libtokenizer_std_specs.rlib'}",
                   "-L", f"dependency={exports}", str(folder / "tokenizer_harness.rs")]
        baseline, baseline_record = run("baseline", command)
        if baseline.returncode or baseline_record["errors"] != 0:
            raise SystemExit(f"Unmodified tokenizer proof failed:\n{baseline.stdout}")
        print(baseline.stdout.strip(), flush=True)
        rejected = []
        for name, (file, before, after) in MUTATIONS.items():
            source = folder / "src" / file
            source.write_text(originals[file].replace(before, after, 1))
            result, record = run(name, command)
            source.write_text(originals[file])
            if result.returncode == 0 or not record["errors"] or not any(
                message in result.stdout for message in SEMANTIC_FAILURES
            ):
                raise SystemExit(f"{name}: expected semantic proof failure, got:\n{result.stdout}")
            rejected.append(record)
            print(f"rejected: {name}", flush=True)
        version = subprocess.run([verifier, "--version"], env=environment, text=True,
                                 capture_output=True, check=True).stdout.strip()
        report = {"scope": "Executable tokenizer algorithm refinement and ordinary-return logical cleanup",
                  "verifier": version, "no_cheating": True,
                  "extra_std_premise": "core::str::from_utf8 exact bytes and UTF-8 validity; opaque Utf8Error type",
                  "stdlib_export": shim_record,
                  "stdlib_note": "Exporting premises does not prove their validity.",
                  "stdlib_import_sha256": {name: digest(exports / name)
                                           for name in ("std.vir", "libtokenizer_std_specs.rlib")},
                  "baseline": baseline_record, "mutations_rejected": rejected,
                  "source_snapshot_sha256": inputs,
                  "gate_script_sha256": digest(Path(__file__)),
                  "provenance_note": "Exact proof input snapshot; not compiler-to-binary attestation.",
                  "excluded": ["Hugging Face semantic equivalence", "physical erasure",
                               "timing and memory-access side channels", "OS and compiler correctness"]}
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(report, indent=2) + "\n")
        print(f"All {len(rejected)} production tokenizer mutations rejected. Report: {args.report}")


if __name__ == "__main__":
    main()
