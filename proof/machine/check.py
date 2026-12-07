#!/usr/bin/env python3
"""Check exact production leaf instructions in the Linux ARM64 assurance build.

This command never claims whole-service verification. It generates and checks
Verus goals against the source arithmetic specifications, checks an independent
SMT model, and records every uncovered ELF function and executable byte count.
"""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "proof/machine/aarch64.rs"
PILOT_PATH = ROOT / "proof/compiler-pilot/check.py"
spec = importlib.util.spec_from_file_location("compiler_pilot", PILOT_PATH)
pilot = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pilot)
PRIMITIVES = {"add", "sub", "mul", "div", "neg", "lt", "le", "eq", "to_i32", "from_i32"}
REQUIRED = PRIMITIVES - {"le", "eq"}
TARGET = "aarch64-unknown-linux-musl"


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def inputs():
    paths = set((ROOT / "src").rglob("*.rs"))
    # Bind workspace manifests/build scripts as well as Rust bodies. Walk with
    # build-output pruning, since a prior target tree can contain millions of
    # generated dependency files that are not source inputs to this build.
    for directory, children, files in os.walk(ROOT / "tee"):
        children[:] = [name for name in children if name not in ("target", ".git")]
        for name in files:
            if name.endswith((".rs", ".toml")) or name == "Cargo.lock":
                paths.add(Path(directory) / name)
    # These bytes are embedded by include_bytes! in the production service.
    paths.update((ROOT / "models/tokenizer").glob("*.bin"))
    paths.add(ROOT / "tee/nitro/aws-root.der")
    for directory in (ROOT, ROOT / "tee"):
        paths.update(p for p in (directory / ".cargo").glob("config*") if p.is_file())
        paths.update(p for p in directory.glob("rust-toolchain*") if p.is_file())
    paths.update((ROOT / "proof/machine").glob("*.rs"))
    paths.update([Path(__file__).resolve(), PILOT_PATH, ROOT / "Cargo.toml", ROOT / "Cargo.lock",
                  ROOT / "tee/Cargo.toml", ROOT / "tee/Cargo.lock", ROOT / "tee/nitro/Cargo.toml"])
    return {str(p.relative_to(ROOT)): sha(p) for p in sorted(paths)}


def symbols(data):
    """Inventory only; selected functions also pass the stricter loader checker."""
    if len(data) < 64 or data[:7] != b"\x7fELF\x02\x01\x01":
        raise ValueError("expected ELF64 little-endian")
    shoff = struct.unpack_from("<Q", data, 40)[0]
    shsize, shnum = struct.unpack_from("<HH", data, 58)
    if shsize != 64 or not shnum or shoff + shnum * shsize > len(data):
        raise ValueError("invalid ELF sections")
    sections = [struct.unpack_from("<IIQQQQIIQQ", data, shoff + i * shsize) for i in range(shnum)]
    result = []
    for s in sections:
        _, kind, _, _, offset, size, link, _, _, entsize = s
        if kind != 2:
            continue
        if entsize != 24 or size % 24 or offset + size > len(data) or not 0 < link < shnum:
            raise ValueError("invalid symbol table")
        strings = sections[link]
        if strings[1] != 3 or strings[4] + strings[5] > len(data):
            raise ValueError("invalid strings")
        start, end = strings[4], strings[4] + strings[5]
        for pos in range(offset, offset + size, 24):
            nameidx, info, other, index, value, length = struct.unpack_from("<IBBHQQ", data, pos)
            if nameidx >= strings[5]:
                raise ValueError("invalid symbol string offset")
            stop = data.find(b"\0", start + nameidx, end)
            if stop < 0:
                raise ValueError("unterminated symbol")
            if info & 15 == 2 and index and length:
                result.append({"symbol": data[start + nameidx:stop].decode("ascii"),
                               "address": value, "size": length, "section": index})
    phoff = struct.unpack_from("<Q", data, 32)[0]
    phsize, phnum = struct.unpack_from("<HH", data, 54)
    if phsize != 56 or phoff + phnum * phsize > len(data):
        raise ValueError("invalid program headers")
    executable = []
    for i in range(phnum):
        kind, flags, off, address, _, filesz, memsz, _ = struct.unpack_from("<IIQQQQQQ", data, phoff + phsize * i)
        if kind == 1 and flags & 1:
            executable.append({"address": address, "file_offset": off, "file_bytes": filesz, "memory_bytes": memsz})
    return result, executable


def select(data):
    all_symbols, segments = symbols(data)
    wanted = {}
    for item in all_symbols:
        match = re.fullmatch(r"_RNvNtC[A-Za-z0-9]+_18confined_inference12native_float(\d+)([A-Za-z0-9_]+)", item["symbol"])
        if match and match[2] in PRIMITIVES:
            if int(match[1]) != len(match[2]) or match[2] in wanted.values():
                raise ValueError("ambiguous/malformed production symbol")
            wanted[item["symbol"]] = match[2]
    if not REQUIRED <= set(wanted.values()):
        raise ValueError("missing production primitive symbols: require the machine-assurance feature")
    metadata = {}
    words = pilot.elf_words(data, wanted, metadata)
    return words, metadata, all_symbols, segments


def instruction(word):
    """Untrusted hint only: every returned descriptor is independently proved."""
    d, n, m, c = word & 31, (word >> 5) & 31, (word >> 16) & 31, 0
    if word == pilot.RET:
        kind, d, n, m = 9, 0, 0, 0
    elif word & 0xFFE0FC00 in pilot.BINARY:
        kind = {"add": 0, "sub": 1, "mul": 2, "div": 3}[pilot.BINARY[word & 0xFFE0FC00]]
    elif word & 0xFFFFFC00 == 0x1E214000:
        kind, m = 4, 0
    elif word & 0xFFE0FC1F == 0x1E202000:
        kind, d = 5, 0
    elif word & 0xFFFF0FE0 == 0x1A9F07E0:
        kind, n, m, c = 6, 0, 0, ((word >> 12) & 15) ^ 1
    elif word & 0xFFFFFC00 == 0x1E220000:
        kind, m = 7, 0
    elif word & 0xFFFFFC00 == 0x1E380000:
        kind, m = 8, 0
    else:
        raise ValueError(f"unsupported instruction {word:08x}")
    return f"Instruction {{kind:{kind},d:{d},n:{n},m:{m},condition:{c}}}"


def expected(name):
    return {
        "lt": "out.x[0] == if native_float::lt_value(s.s[0],s.s[1]) {1u64} else {0u64}",
        "le": "out.x[0] == if native_float::le_value(s.s[0],s.s[1]) {1u64} else {0u64}",
        "eq": "out.x[0] == if native_float::eq_value(s.s[0],s.s[1]) {1u64} else {0u64}",
        "to_i32": "out.x[0] == (native_float::i32_value(s.s[0]) as u32) as u64",
        "from_i32": "out.s[0] == native_float::f32_value((s.x[0] as u32) as i32)",
        "neg": "out.s[0] == native_float::neg_value(s.s[0])",
    }.get(name, f"out.s[0] == native_float::{name}_value(s.s[0],s.s[1])")


def program(words, metadata, model=SOURCE):
    text = f'use vstd::prelude::*;\n#[path = {json.dumps(str(model))}] mod machine;\nuse machine::*;\nverus! {{\n'
    for name, code in sorted(words.items()):
        sequence = "seq![" + ",".join(f"0x{w:08x}u32" for w in code) + "]"
        text += f"""pub proof fn service_{name}(s:State)
requires state_ok(s), !s.returned, s.pc == {metadata[name]['address']}u64,
ensures execution({sequence},s).is_some(),
 match execution({sequence},s) {{ None=>false, Some(out)=>
    {expected(name)} && out.returned && out.pc == s.x[30]
    && out.data == s.data && out.sp == s.sp && out.x[30] == s.x[30]
    && out.fetches.len() == s.fetches.len() + {len(code)}
    && (forall|r:int| 8<=r<32 ==> #[trigger] out.s[r] == s.s[r])
    && (forall|r:int| 8<=r<31 ==> #[trigger] out.x[r] == s.x[r])
 }},
{{
"""
        for word in sorted(set(code)):
            text += f" assert(decoded(0x{word:08x}u32)==Some({instruction(word)})) by(compute);\n"
        text += f" comparison_bridge(s.s[0],s.s[1]);\n reveal_with_fuel(execution,8);\n execution_frame({sequence},s);\n}}\n"
    return text + "}\n"


def verify(verus, source, log, failure=False):
    command = [str(verus), "--crate-type", "lib", "--no-cheating", "--triggers-mode", "silent", str(source)]
    started = time.monotonic()
    run = subprocess.run(command, cwd=ROOT, capture_output=True, text=True, timeout=120)
    output = run.stdout + run.stderr
    log.write_text(output)
    counts = re.findall(r"verification results:: (\d+) verified, (\d+) errors?", output)
    if failure:
        accepted = (run.returncode != 0 and counts and int(counts[-1][1]) > 0
            and re.search(r"error: (?:assertion failed|postcondition not satisfied|`bit_vector` assertion not satisfied)", output)
            and not re.search(r"timeout|timed out|rlimit|resource limit|error\[E|not supported|cannot find|unexpected token", output, re.I))
    else:
        accepted = run.returncode == 0 and counts and all(int(errors) == 0 for _, errors in counts)
    if not accepted:
        raise ValueError(f"{'semantic rejection' if failure else 'proof'} failed: {log}")
    return {"command": command, "exit": run.returncode, "expected_semantic_failure": failure,
            "counts": counts, "seconds": round(time.monotonic() - started, 3), "log": log.name, "log_sha256": sha(log)}


def build(out, version, assurance=True):
    command = ["cargo", "build", "--manifest-path", "tee/Cargo.toml", "--release", "--offline", "--locked",
               "--target", TARGET, "-p", "confined-nitro", "--no-default-features", "--features",
               "machine-assurance" if assurance else "service", "--bin", "nitro-service"]
    env = os.environ.copy()
    sysroot = subprocess.check_output(["rustc", "--print", "sysroot"], text=True).strip()
    host = next(line[6:] for line in version.splitlines() if line.startswith("host: "))
    env["CARGO_TARGET_AARCH64_UNKNOWN_LINUX_MUSL_LINKER"] = str(Path(sysroot) / "lib/rustlib" / host / "bin/rust-lld")
    label = "assurance" if assurance else "default"
    with tempfile.TemporaryDirectory(prefix=f"{label}-build-", dir=out) as directory:
        env["CARGO_TARGET_DIR"] = directory
        log = out / f"{label}-build.log"
        with log.open("w") as stream:
            subprocess.run(command, cwd=ROOT, env=env, stdout=stream, stderr=subprocess.STDOUT, check=True, timeout=900)
        artifact = out / ("nitro-service" if assurance else "nitro-service-default")
        shutil.copyfile(Path(directory) / TARGET / "release/nitro-service", artifact)
    return artifact, {"command": command, "log": log.name, "log_sha256": sha(log)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / "target/service-machine")
    parser.add_argument("--artifact", type=Path, help="analyze an existing artifact; no claim it was built from the current source snapshot")
    parser.add_argument("--check-default-build", action="store_true")
    parser.add_argument("--require-whole-program", action="store_true")
    args = parser.parse_args()
    out = args.output.resolve(); out.mkdir(parents=True, exist_ok=True)
    receipt = out / "report.json"; receipt.unlink(missing_ok=True)
    os.environ.setdefault("RUST_MIN_STACK", "67108864")
    verus = Path(os.environ.get("ZDR_VERUS", ""))
    solver = verus.parent / "z3"
    if not verus.is_file() or not solver.is_file():
        raise ValueError("source scripts/env.sh first")
    before = inputs()
    tool_hashes = {"verus": sha(verus), "z3": sha(solver)}
    version = subprocess.check_output(["rustc", "-vV"], text=True)
    if not version.startswith("rustc 1.100.0 "):
        raise ValueError("requires the pinned Rust 1.100.0 compiler")
    if args.artifact:
        artifact, build_info = args.artifact.resolve(), None
    else:
        artifact, build_info = build(out, version)
    data = artifact.read_bytes(); artifact_hash = hashlib.sha256(data).hexdigest()
    words, metadata, all_symbols, segments = select(data)
    generated = out / "service.rs"; generated.write_text(program(words, metadata))
    proofs = [verify(verus, generated, out / "service-proof.log")]
    for name, code in words.items():
        answer = pilot.solve(solver, code, pilot.EXPECTED["assurance_" + name], out / (name + ".smt2"), "assurance_" + name in pilot.INTEGER_RESULTS)
        if answer != "unsat":
            raise ValueError("independent arithmetic check failed: " + name)
        metadata[name].update({"words": [f"{w:08x}" for w in code], "source_specification": expected(name), "smt": answer})
    mutations = {
        "add-is-sub": ("add", [(words["add"][0] & ~0xF000) | 0x3000, pilot.RET]),
        "subtract-unrelated-register": ("sub", [(words["sub"][0] & ~0x1F0000) | (7 << 16), pilot.RET]),
        "comparison-inverted": ("lt", [words["lt"][0], words["lt"][1] ^ 0x1000, pilot.RET]),
        "conversion-unrelated-register": ("to_i32", [(words["to_i32"][0] & ~0x3E0) | (7 << 5), pilot.RET]),
    }
    for label, (name, code) in mutations.items():
        mutant = out / f"{label}.rs"; mutant.write_text(program({name: code}, metadata))
        proofs.append(verify(verus, mutant, out / f"{label}.log", failure=True))
        if pilot.solve(solver, code, pilot.EXPECTED["assurance_" + name], out / f"{label}.smt2", "assurance_" + name in pilot.INTEGER_RESULTS) != "sat":
            raise ValueError("machine mutation lacks a concrete SMT counterexample: " + label)
    original = SOURCE.read_text().replace('"../../src/native_float.rs"', json.dumps(str(ROOT / "src/native_float.rs"))).replace('"../../src/float_bits.rs"', json.dumps(str(ROOT / "src/float_bits.rs")))
    model_mutations = {
        "decoder-wrong-operand": ("let n = ((word >> 5) & 31) as u8;", "let n = ((word >> 6) & 31) as u8;"),
        "decoder-omits-add": ("word & 0xffe0fc00 == 0x1e202800", "word & 0xffe0fc00 == 0x1e202801"),
        "write-callee-saved": ("s.s.update(i.d as int, native_float::add_value(a, b))", "s.s.update(8, native_float::add_value(a, b))"),
        "alter-data-memory": ("sp: s.sp, data: s.data,", "sp: s.sp, data: Map::empty(),"),
        "alter-stack": ("sp: s.sp, data: s.data,", "sp: 0, data: s.data,"),
        "wrong-return-register": ("pc: if i.kind == 9 { s.x[30] }", "pc: if i.kind == 9 { s.x[29] }"),
        "omit-instruction-fetch": ("fetches: s.fetches.push(s.pc), returned:", "fetches: s.fetches, returned:"),
    }
    for label, (old, new) in model_mutations.items():
        if original.count(old) != 1:
            raise ValueError("mutation anchor changed: " + label)
        mutant = out / f"{label}.rs"; mutant.write_text(original.replace(old, new))
        proofs.append(verify(verus, mutant, out / f"{label}.log", failure=True))
    for label, changed in {"divergent-loader-mapping": pilot.divergent_mapping(data), "overlapping-load-pages": pilot.overlapping_load_page(data)}.items():
        try:
            select(changed)
        except ValueError:
            pass
        else:
            raise ValueError("malformed loader image accepted: " + label)
    default = None
    if args.check_default_build:
        default_artifact, default_build = build(out, version, assurance=False)
        default = {"artifact_sha256": sha(default_artifact), "build": default_build,
                   "certified_bytes": 0, "explanation": "Default inline optimization differs; the leaf theorems do not certify this artifact."}
    certified_names = {value["symbol"] for value in metadata.values()}
    uncovered = [s for s in all_symbols if s["symbol"] not in certified_names]
    coverage = {"certified_function_count": len(metadata), "certified_instruction_bytes": sum(x["size"] for x in metadata.values()),
                "total_executable_file_bytes": sum(s["file_bytes"] for s in segments), "executable_segments": segments,
                "uncovered_function_count": len(uncovered), "uncovered_functions": uncovered,
                "whole_program_complete": False,
                "uncovered_categories": ["calling code and ABI establishment", "other inference operations", "crypto and libraries", "memory access and allocation", "startup, FP control setup, system calls and termination", "all effects, zeroization, timing and microarchitecture"]}
    (out / "coverage.json").write_text(json.dumps(coverage, indent=2) + "\n")
    if before != inputs() or sha(artifact) != artifact_hash or {"verus": sha(verus), "z3": sha(solver)} != tool_hashes:
        raise ValueError("source, artifact or tools changed during validation")
    report = {"schema": 1, "kind": "conditional-production-leaf-machine-proof", "target": TARGET,
              "profile": "machine-assurance", "whole_program_complete": False, "default_build": default,
              "artifact": str(artifact), "artifact_sha256": artifact_hash, "rustc": version.strip(), "build": build_info,
              "source_binding": "fresh-offline-build" if build_info else "existing-artifact-not-source-build-attested",
              "sources_sha256": before, "tools_sha256": tool_hashes, "functions": metadata, "proofs": proofs,
              "generated_proof_sha256": sha(generated), "coverage_sha256": sha(out / "coverage.json"),
              "smt_queries_sha256": {p.name: sha(p) for p in sorted(out.glob("*.smt2"))},
              "assumptions": ["A64 scalar instruction semantics as the explicit model projects onto canonical-NaN result values", "FPCR=0 remains stable, FP enabled, exceptions masked, OS preserves thread state", "instruction memory at entry equals ELF-mapped analyzed words, no self modification", "ELF parser, builder and symbol/source selection are reviewed adapters", "Verus, vstd existing bit-conversion contracts, SMT solvers and their logic", "valid scalar ABI inputs and return address; no claim about call-site or complete-service refinement"]}
    if args.require_whole_program:
        # Preserve useful partial evidence without publishing a passing receipt
        # for a stronger claim this run explicitly failed to establish.
        (out / "partial-report.json").write_text(json.dumps(report, indent=2) + "\n")
        raise SystemExit("Whole-program assurance unavailable: uncovered functions/effects remain; see coverage.json and partial-report.json")
    receipt.write_text(json.dumps(report, indent=2) + "\n")
    print(f"PASS: {len(metadata)} production leaf proofs and SMT checks; 11 semantic mutants and 2 malformed ELF mappings rejected")
    print(f"COVERAGE: {coverage['certified_instruction_bytes']}/{coverage['total_executable_file_bytes']} executable file bytes; {len(uncovered)} function symbols uncovered")
    print(receipt)


if __name__ == "__main__":
    main()
