#!/usr/bin/env python3
"""Compare actual AArch64 machine instructions, not source/IR resemblance."""
import hashlib
import json
import platform
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parent
if (platform.system(), platform.machine()) != ("Darwin", "arm64"):
    raise SystemExit("This codegen gate currently supports macOS ARM64; port the disassembly gate for other hosts.")
binary = root / "target/release/examples/codegen"
assembly = subprocess.check_output(["xcrun", "llvm-objdump", "-d", str(binary)], text=True)

def instructions(symbol):
    match = re.search(rf"^[0-9a-f]+ <_{symbol}>:\n(.*?)(?=^[0-9a-f]+ <|\Z)",
                      assembly, re.M | re.S)
    if not match:
        raise SystemExit(f"Missing symbol {symbol}")
    rows = re.findall(r"^\s*[0-9a-f]+:\s+([0-9a-f]{8})\s+(\S+).*", match[1], re.M)
    # Require a single straight-line body. Do not silently truncate at an early
    # return: that could hide a second block with different behavior.
    if not rows or rows[-1][1] != "ret" or sum(op == "ret" for _, op in rows) != 1:
        raise SystemExit(f"Expected exactly one final return in {symbol}")
    for _, op in rows:
        if op in {"b", "bl", "blr", "br", "cbz", "cbnz", "tbz", "tbnz"} or op.startswith("b."):
            raise SystemExit(f"Unexpected control flow in {symbol}: {op}")
    return rows

baseline = instructions("baseline_dot_64")
prototype = instructions("prototype_dot_64")
assert baseline == prototype, "Proof-erased and baseline machine instructions differ"
ops = [op for _, op in prototype]
assert "fmul.4s" in ops and "fadd" in ops, "Expected hardware FP instructions missing"
assert not any(op in {"fcmp", "fcmpe", "fcsel"} for op in ops)
words = b"".join(bytes.fromhex(word) for word, _ in prototype)
report = {
    "host": f"{platform.system()}-{platform.machine()}",
    "rustc": subprocess.check_output(["rustc", "--version"], text=True).strip(),
    "rustc_verbose": subprocess.check_output(["rustc", "-vV"], text=True).strip(),
    "build": "cargo rustc --offline --locked --release --manifest-path experiments/native-float/Cargo.toml --example codegen -- --emit=asm,llvm-ir",
    "instructions_identical": True,
    "instruction_count_per_function": len(prototype),
    "hardware_float_multiply": "fmul.4s",
    "hardware_float_add": "fadd",
    "instruction_words_sha256": hashlib.sha256(words).hexdigest(),
    "binary_sha256": hashlib.sha256(binary.read_bytes()).hexdigest(),
    "sources_sha256": {
        str(path.relative_to(root.parent.parent)): hashlib.sha256(path.read_bytes()).hexdigest()
        for path in [root / "lib.rs", root / "bit_contracts.rs", root / "examples/codegen.rs",
                     root.parent.parent / "src/session.rs"]
    },
    "scope": "Fixed 64-element dot, pinned compiler and this host; no TEE or compiler-correctness claim.",
}
destination = root / "target/codegen-report.json"
destination.write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps(report, indent=2))
