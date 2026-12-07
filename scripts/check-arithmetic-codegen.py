#!/usr/bin/env python3
"""Compare actual production wrapper and baseline ARM64 instructions.

Build first (after sourcing scripts/env.sh):
  cargo build --offline --locked --release --example arithmetic_codegen
This host-specific gate is evidence about overhead, not compiler verification.
"""
import hashlib
import json
import platform
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parent.parent
if (platform.system(), platform.machine()) != ("Darwin", "arm64"):
    raise SystemExit("Codegen gate currently supports macOS ARM64; port disassembly for other hosts.")
binary = root / "target/release/examples/arithmetic_codegen"
subprocess.run([str(binary)], check=True)
assembly = subprocess.check_output(["xcrun", "llvm-objdump", "-d", str(binary)], text=True)
symbol_table = subprocess.check_output(["xcrun", "llvm-nm", "-n", str(binary)], text=True)
symbol_addresses = {name: int(address, 16) for address, name in re.findall(
    r"^([0-9a-f]+) T _(\S+)$", symbol_table, re.M)}


def instructions(symbol):
    if symbol not in symbol_addresses:
        raise SystemExit(f"Missing symbol {symbol}")
    # LLVM may merge identical functions into aliases. Resolve the actual
    # address from the symbol table rather than requiring both printed labels.
    address = symbol_addresses[symbol]
    match = re.search(rf"^0*{address:x} <[^>]+>:\n(.*?)(?=^[0-9a-f]+ <|\Z)",
                      assembly, re.M | re.S)
    if not match:
        raise SystemExit(f"Missing symbol {symbol}")
    rows = re.findall(r"^\s*[0-9a-f]+:\s+([0-9a-f]{8})\s+(\S+).*", match[1], re.M)
    if not rows or rows[-1][1] != "ret" or sum(op == "ret" for _, op in rows) != 1:
        raise SystemExit(f"Expected exactly one final return in {symbol}")
    for _, op in rows:
        if op in {"b", "bl", "blr", "br", "cbz", "cbnz", "tbz", "tbnz"} or op.startswith("b."):
            raise SystemExit(f"Unexpected control flow in {symbol}: {op}")
    return rows


comparisons = {}
for name in ("dot_64", "lanes_64"):
    baseline = instructions(f"baseline_{name}")
    integrated = instructions(f"integrated_{name}")
    if baseline != integrated:
        raise SystemExit(f"Production wrapper and baseline instructions differ for {name}")
    ops = [op for _, op in integrated]
    if not any(op.startswith("fmul") for op in ops) or not any(op.startswith("fadd") for op in ops):
        raise SystemExit(f"Expected hardware float operations missing for {name}")
    if any(op in {"fcmp", "fcmpe", "fcsel"} for op in ops):
        raise SystemExit(f"Unexpected floating-point classification/select for {name}")
    words = b"".join(bytes.fromhex(word) for word, _ in integrated)
    comparisons[name] = {
        "instructions_identical": True,
        "merged_symbol_aliases": symbol_addresses[f"baseline_{name}"] == symbol_addresses[f"integrated_{name}"],
        "instruction_count_per_function": len(integrated),
        "instruction_words_sha256": hashlib.sha256(words).hexdigest(),
    }

report = {
    "host": f"{platform.system()}-{platform.machine()}",
    "rustc_verbose": subprocess.check_output(["rustc", "-vV"], text=True).strip(),
    "build": "cargo build --offline --locked --release --example arithmetic_codegen",
    "comparisons": comparisons,
    "binary_sha256": hashlib.sha256(binary.read_bytes()).hexdigest(),
    "sources_sha256": {
        str(path.relative_to(root)): hashlib.sha256(path.read_bytes()).hexdigest()
        for path in [root / "src/native_float.rs", root / "src/float_bits.rs",
                     root / "examples/arithmetic_codegen.rs", Path(__file__).resolve()]
    },
    "scope": "Fixed 64-element sequential/eight-lane reductions, pinned compiler and host; no TEE or compiler-correctness claim.",
}
(root / "target/arithmetic-codegen-report.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps(report, indent=2))
