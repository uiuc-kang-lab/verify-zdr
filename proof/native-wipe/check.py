#!/usr/bin/env python3
"""Prove selected cleanup bytes in a freshly built default Linux ARM64 service.

This is a normal-return architectural-memory certificate. The HMAC caller
result is conditional on explicit native hash-call contracts, not a proof of
those dependencies or a whole-program/all-lifetimes/physical-erasure result.
"""
import argparse
import fcntl
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    value = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(value)
    return value


elf = module("native_wipe_elf", HERE / "elf.py")
reuse = module("native_wipe_upstream", ROOT / "proof/crypto-reuse/curves/check.py")
HELPER_THEOREMS = ("CLEAR_BYTES_SUBROUTINE_CORRECT", "CLEAR_BYTES_SUBROUTINE_SAFE",
                   "NOISE_WIPE_SUBROUTINE_CORRECT", "NOISE_WIPE_SUBROUTINE_SAFE")
# Half-open instruction ranges. Each lemma has its own entry hypotheses.
CALLER_RANGES = {
    "HMAC_FIRST_HASH_CALL": (0, 88),
    "HMAC_SECOND_HASH_CALL": (88, 116),
    "HMAC_INNER_WIPE_CALL": (116, 132),
    "HMAC_OUTER_WIPE_CALL": (132, 148),
    "HMAC_EPILOGUE_ACCESSES": (148, 292),
}
CALLER_LEMMAS = tuple(CALLER_RANGES) + (
    "HMAC_INNER_WIPE_ZERO", "HMAC_OUTER_WIPE_ZERO", "HMAC_POSTHASH_PADS_ZERO")
HASH_THEOREMS = (
    "SHA256_RESOLVER_SELECT", "SHA256_ALLOCATOR_CALL", "SHA256_RESOLVER_RETURNS_TABLE",
    "NSM_HASH_DELEGATE", "CONSTRUCTOR_REQUESTS_SHA256", "CONSTRUCTOR_CAPTURES_HASH",
    "CONSTRUCTOR_STORES_HASH", "HASH_RESET_CALL_SETUP", "HASH_LEFT_INPUT_CALL_SETUP",
    "HASH_RIGHT_INPUT_CALL_SETUP", "HASH_RESULT_CALL_SETUP", "HASH_RETURN_FRAME",
    "SHA256_RESET_SUBROUTINE",
)
HMAC_ENTRY_THEOREMS = HELPER_THEOREMS + CALLER_LEMMAS + ("HMAC_SUBROUTINE_PADS_ZERO",)
THEOREMS = HMAC_ENTRY_THEOREMS + ("HMAC_CLEANUP_SUFFIX_SAFE",)
COMPLETION = "ZDR_NATIVE_WIPE_PROOF_COMPLETE"
SCOPE = ("Default Linux ARM64 clear_bytes, Noise wipe adapter and conditional HMAC caller cleanup; "
         "architectural memory on normal return only")


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def inputs():
    result = elf.machine.inputs()
    for path in sorted(HERE.glob("*")):
        if path.suffix in (".py", ".ml"):
            result[str(path.relative_to(ROOT))] = sha(path)
    for name in ("check.py", "lock.json"):
        path = ROOT / "proof/crypto-reuse/curves" / name
        result[str(path.relative_to(ROOT))] = sha(path)
    return result


def proof_footer(theorems=THEOREMS):
    # Print only closed theorems, after checking the kernel's axiom inventory.
    text = "\nHol_lib.check_axioms ();;\n"
    for name in theorems:
        text += (f'if hyp {name} <> [] then failwith "Open theorem: {name}";;\n'
                 f'Printf.printf "ZDR_THEOREM {name}\\n%s\\nZDR_END_THEOREM {name}\\n%!" '
                 f'(string_of_thm {name});;\n')
    return text + f'print_endline "{COMPLETION}";;\n'


def validate_log(text, theorems=THEOREMS):
    if re.search(r"error:|exception:|fatal error", text, re.I):
        raise RuntimeError("Proof log contains an error/exception")
    position, statements = 0, {}
    for name in theorems:
        start, end = f"ZDR_THEOREM {name}\n", f"ZDR_END_THEOREM {name}\n"
        if text.count(start) != 1 or text.count(end) != 1:
            raise RuntimeError(f"Missing or duplicate closed theorem: {name}")
        begin = text.index(start)
        finish = text.index(end)
        if begin < position or finish <= begin + len(start):
            raise RuntimeError(f"Invalid theorem output order/body: {name}")
        statement = text[begin + len(start):finish].strip()
        if not statement.startswith("|-"):
            raise RuntimeError(f"Theorem is not closed: {name}")
        statements[name] = statement
        position = finish + len(end)
    if text.count(COMPLETION) != 1 or text[position:].strip() != COMPLETION:
        raise RuntimeError("Missing, duplicate or premature proof completion")
    return statements


def check_unchanged(before, after, files):
    if before != after:
        raise RuntimeError("Repository proof/build inputs changed during verification")
    for path, expected in files.items():
        if sha(path) != expected:
            raise RuntimeError(f"Verified input or executable changed during verification: {path}")


def check_tools(tools):
    for name, entry in tools.items():
        command = entry.get("command")
        path = shutil.which(command) if command else entry.get("invocation_path", entry["path"])
        if (path is None or (command and path != entry["invocation_path"])
                or str(Path(path).resolve()) != entry["path"] or sha(path) != entry["sha256"]):
            raise RuntimeError(f"Tool invocation changed during verification: {name}")


def source_inventory(tools, fetch=False):
    evidence, paths = {}, {}
    for name in ("s2n_bignum", "hol_light"):
        evidence[name] = {}
        paths[name] = reuse.sources(tools, reuse.LOCK[name], fetch, evidence[name])
    return paths, evidence


def validate_gmp(archive):
    """Select one recorded static GMP archive without a global linker override."""
    if archive is None:
        return None
    archive = Path(archive).absolute()
    if archive.name != "libgmp.a" or archive.is_symlink() or not archive.is_file():
        raise RuntimeError("--gmp-archive must name a regular libgmp.a")
    if not archive.read_bytes().startswith(b"!<arch>\n"):
        raise RuntimeError("GMP input is not a static archive")
    parent = archive.parent.resolve()
    if any(parent.glob("libgmp*.dylib")) or any(parent.glob("libgmp.so*")) or (parent / "libgmp.tbd").exists():
        raise RuntimeError("A dynamic GMP library could shadow the selected static archive")
    return {"path": str(archive.resolve()), "invocation_path": str(archive), "sha256": sha(archive)}


def environment(hol):
    env = dict(os.environ, HOLDIR=str(hol), HOLLIGHT_DIR=str(hol), HOLLIGHT_USE_MODULE="1")
    # Ignore ambient source/library search paths, compiler dispatch overrides,
    # and shell/loader injection. The authenticated commands set any required
    # OCaml options themselves; PATH still selects the recorded toolchain.
    blocked = {"HOLLIGHT_LOAD_PATH", "HOL_ML_PATH", "CAMLLIB", "CAML_LD_LIBRARY_PATH",
               "MAKEFILES", "MAKEFLAGS", "MFLAGS", "BASH_ENV", "ENV",
               "LIBRARY_PATH", "LD_PRELOAD", "LD_LIBRARY_PATH", "LD_AUDIT"}
    for key in tuple(env):
        if key in blocked or key.startswith(("OCAML", "DYLD_")):
            env.pop(key)
    return env


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tools", type=Path, default=Path(os.environ.get(
        "ZDR_NATIVE_WIPE_TOOLS", ROOT / ".tools/crypto-reuse/curves")))
    parser.add_argument("--output", type=Path)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--hash-dispatch", action="store_true",
                       help="Replay caller lemmas and the Linux SHA256 resolver/adapter segments")
    modes.add_argument("--hmac-entry-contract", action="store_true",
                       help="Prove both pads zero from HMAC entry to return under native hash contracts")
    modes.add_argument("--caller-lemmas-only", action="store_true",
                        help="Replay helper, call-site, epilogue and post-hash pad-zero theorems only")
    parser.add_argument("--fetch", action="store_true")
    parser.add_argument("--gmp-archive", type=Path,
                        default=os.environ.get("ZDR_NATIVE_WIPE_GMP_ARCHIVE"),
                        help="Optional isolated static libgmp.a for the HOL native toolchain")
    parser.add_argument("--timeout-seconds", type=int, default=1800,
                        help="Maximum duration of each proof/build step")
    parser.add_argument("--require-whole-program", action="store_true")
    args = parser.parse_args()
    partial = args.caller_lemmas_only or args.hash_dispatch
    theorems = HELPER_THEOREMS + CALLER_LEMMAS if partial else THEOREMS
    default_output = "native-wipe-lemmas" if partial else "native-wipe"
    if args.hash_dispatch:
        theorems += HASH_THEOREMS
        default_output = "native-hash-dispatch"
    elif args.hmac_entry_contract:
        theorems = HMAC_ENTRY_THEOREMS
        default_output = "native-hmac-entry-contract"
    out = (args.output or ROOT / "target" / default_output).resolve()
    tools = args.tools.resolve()
    out.mkdir(parents=True, exist_ok=True)
    receipt = out / "receipt.json"
    receipt.unlink(missing_ok=True)
    started = time.monotonic()
    record = {"schema": 1, "passed": False, "scope": ("ARM64 wipe helper, adapter, HMAC call sites and post-hash pad cleanup" if partial else SCOPE),
              "requested_proof": "caller_lemmas" if partial else "conditional_caller",
              "whole_program": False, "step_timeout_seconds": args.timeout_seconds}
    if args.hash_dispatch:
        record["requested_proof"] = "hash_dispatch"
        record["scope"] += "; linked SHA256 resolver, native adapter segments and reset method"
    elif args.hmac_entry_contract:
        record["requested_proof"] = "hmac_entry_contract"
        record["scope"] = "Default Linux ARM64 HMAC pad zeroing from function entry to normal return under native hash contracts"
    logs = []
    lock = None
    try:
        if args.timeout_seconds <= 0:
            raise RuntimeError("--timeout-seconds must be positive")
        if args.require_whole_program:
            raise RuntimeError("Whole-program proof is unavailable; this is a scoped cleanup proof")
        if out.is_relative_to(tools) or tools.is_relative_to(out):
            raise RuntimeError("Proof output and authenticated source trees must be disjoint")
        tools.mkdir(parents=True, exist_ok=True)
        # The two replay commands rebuild the same trusted HOL products. A
        # concurrent invocation of this checker must not clobber those products.
        lock = (tools / ".native-wipe.lock").open("a")
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as error:
            raise RuntimeError("Another native-wipe replay is using this tool directory") from error
        before = inputs()
        record["repository_inputs"] = before
        paths, original = source_inventory(tools, args.fetch)
        record["source_inputs"] = original
        hol, s2n = paths["hol_light"], paths["s2n_bignum"]
        env = environment(hol)
        record["gmp_archive"] = validate_gmp(args.gmp_archive)
        for name in ("ocaml", "ocamlc", "ocamlopt", "ocamlopt.byte", "ocamlmktop", "ocamlfind", "camlp5", "camlp5r",
                     "make", "clang", "rustc", "cargo"):
            path = shutil.which(name)
            if path is None:
                raise RuntimeError(f"Missing {name}; activate the pinned Rust and isolated HOL environment")
            record.setdefault("tools", {})[name] = {
                "command": name, "invocation_path": path,
                "path": str(Path(path).resolve()), "sha256": sha(path)}
        # findlib.conf may dispatch ocamlopt to another program. Override that
        # lookup with the compiler whose bytes we actually recorded.
        env["OCAMLFIND_COMMANDS"] = " ".join(
            name + "=" + record["tools"][name]["path"] for name in ("ocamlc", "ocamlopt", "ocamlmktop"))
        record["ocamlfind_compiler_dispatch"] = env["OCAMLFIND_COMMANDS"]
        version = subprocess.check_output(["rustc", "-vV"], text=True, timeout=30)
        if not version.startswith("rustc 1.100.0 "):
            raise RuntimeError("Requires the pinned Rust 1.100.0 compiler")
        record["rustc_version"] = version
        sysroot = Path(subprocess.check_output(["rustc", "--print", "sysroot"], text=True, timeout=30).strip())
        record["rust_sysroot"] = str(sysroot)
        host = next(line[6:] for line in version.splitlines() if line.startswith("host: "))
        # rustup proxies alone do not identify the compiler actually executed.
        for name, path in {"rustc_actual": sysroot / "bin/rustc", "cargo_actual": sysroot / "bin/cargo",
                           "rust_lld": sysroot / "lib/rustlib" / host / "bin/rust-lld"}.items():
            record["tools"][name] = {"invocation_path": str(path), "path": str(path.resolve()), "sha256": sha(path)}
        artifact, build = elf.machine.build(out, version, assurance=False)
        logs.append(out / build["log"])
        record.update(build=build, artifact={"path": str(artifact), "sha256": sha(artifact)},
                      build_profile={"target": elf.machine.TARGET, "features": ["service"],
                                     "default_features": False, "fresh_target_directory": True})
        extracted = elf.extract(artifact.read_bytes())
        record["extraction"] = extracted
        hmac = elf.extract_hmac(artifact.read_bytes())
        record["hmac_extraction"] = hmac
        record["unproved_dependencies"] = [{
            "name": "native_hash_call_contract",
            "discharged": False,
            "artifact_dependency": hmac["hash_dependency"],
            "used_by": ["HMAC_SUBROUTINE_PADS_ZERO"],
            "obligation": ("The deployed receiver must satisfy the hash domain at entry. Both native "
                           "hash calls must meet the domain, normal-return and frame conditions used "
                           "by hmac_entry.ml, including preservation of the required registers, code "
                           "and live caller memory."),
        }]
        inventory, segments = elf.machine.symbols(artifact.read_bytes())
        selected = {entry["symbol"] for entry in extracted["symbols"].values()}
        if not partial:
            selected.add(hmac["caller"]["symbol"])
        record["coverage"] = {
            "executable_file_bytes": sum(segment["file_bytes"] for segment in segments),
            "uncovered_function_symbols": [entry for entry in inventory if entry["symbol"] not in selected],
            "conditional_function_symbols": [] if partial else [hmac["caller"]],
            "native_hash_contract_discharged": False,
            "call_inventory_is_complete": False,
        }
        # A fresh directory prevents stale OCaml modules from shadowing inputs.
        work = Path(tempfile.mkdtemp(prefix="proof-", dir=out))
        files = {str(artifact): sha(artifact)}
        if record["gmp_archive"] is not None:
            # Expose only the selected archive to the linker, never arbitrary
            # neighboring archives that might shadow native dependencies.
            gmp = work / "gmp"
            gmp.mkdir()
            staged = gmp / "libgmp.a"
            shutil.copyfile(record["gmp_archive"]["path"], staged)
            if sha(staged) != record["gmp_archive"]["sha256"]:
                raise RuntimeError("GMP archive changed while staging")
            files[str(staged)] = sha(staged)
            env["LIBRARY_PATH"] = str(gmp)
        for name, variable in (("helper", "ZDR_CLEAR_BYTES_BIN"), ("noise_adapter", "ZDR_NOISE_WIPE_BIN")):
            path = work / (name + ".bin")
            path.write_bytes(b"".join(struct.pack("<I", word) for word in extracted["words"][name]))
            env[variable] = str(path)
            files[str(path)] = sha(path)
        hmac_path = work / "hmac.bin"
        hmac_path.write_bytes(b"".join(struct.pack("<I", word) for word in hmac["words"]))
        env["ZDR_HMAC_BIN"] = str(hmac_path)
        files[str(hmac_path)] = sha(hmac_path)
        proof_paths = [HERE / "clear_bytes.ml", HERE / "hmac.ml"]
        if not partial:
            proof_paths.append(HERE / "hmac_entry.ml")
        if args.hash_dispatch:
            profile = elf.extract_hash_dispatch(artifact.read_bytes(), hmac)
            record["hash_dispatch"] = profile
            record["hash_dispatch"]["indirect_transfers_proved"] = False
            code = {**profile["words"], "adapter": hmac["hash_dependency"]["words"]}
            for name, words in code.items():
                path = work / ("hash-" + name + ".bin")
                path.write_bytes(struct.pack(f"<{len(words)}I", *words))
                env["ZDR_HASH_" + name.upper() + "_BIN"] = str(path)
                files[str(path)] = sha(path)
            proof_paths.append(HERE / "hash_adapter.ml")
        record["verified_bytes"] = files.copy()
        # No cached kernel/parser or compiled theorem is an acceptance input.
        def run(command, cwd, name):
            log = out / name
            logs.append(log)
            return reuse.run(command, cwd, env, log, args.timeout_seconds)
        run(["make", "clean"], hol, "hol-clean.log")
        run(["make", "HOLLIGHT_USE_MODULE=1", "hol.sh", "hol_lib.cmxa"], hol, "hol-build.log")
        template, expanded = work / "input.ml", work / "proof.ml"
        template.write_text("".join(f'loadt {json.dumps(str(path))};;\n' for path in proof_paths)
                            + proof_footer(theorems))
        run(["ocaml", str(hol / "inline_load.ml"), str(template), str(expanded)], s2n, "proof-inline.log")
        compiled, executable = work / "proof.cmx", work / "proof.native"
        run([str(hol / "hol.sh"), "compile", str(expanded), "-o", str(compiled), "-w", "-a"],
            s2n, "proof-build.log")
        run([str(hol / "hol.sh"), "link", str(compiled), "-o", str(executable)], s2n, "proof-link.log")
        for path in (template, expanded, compiled, executable, hol / "hol_lib.cmxa", hol / "hol_lib.a",
                     hol / "pa_j.cmo", hol / "hol.sh"):
            files[str(path)] = sha(path)
        files.update({value["path"]: value["sha256"] for value in record["tools"].values()})
        if record["gmp_archive"] is not None:
            files[record["gmp_archive"]["path"]] = record["gmp_archive"]["sha256"]
        run([str(executable)], s2n, "proof.log")
        statements = validate_log((out / "proof.log").read_text(), theorems)
        _, after = source_inventory(tools)
        for name in original:
            for field in ("archive_sha256", "source_sha256", "allowed_generated_files"):
                if original[name][field] != after[name][field]:
                    raise RuntimeError("Pinned upstream sources changed during verification")
        check_unchanged(before, inputs(), files)
        check_tools(record["tools"])
        if validate_gmp(args.gmp_archive) != record["gmp_archive"]:
            raise RuntimeError("Selected GMP archive changed during verification")
        if (subprocess.check_output(["rustc", "--print", "sysroot"], text=True, timeout=30).strip() != str(sysroot)
                or subprocess.check_output(["rustc", "-vV"], text=True, timeout=30) != version):
            raise RuntimeError("Active Rust toolchain changed during verification")
        record.update(passed=True, theorems=statements, source_outputs=after,
                      verified_files=files, certified_code_bytes=sum(len(x) * 4 for x in extracted["words"].values()),
                      conditional_caller_code_bytes=0 if partial else len(hmac["words"]) * 4,
                      assumptions=["Pinned HOL kernel, parser, OCaml toolchain and ARM semantics are sound",
                                   "Valid ABI inputs, writable private slice, immutable disjoint code",
                                   "HMAC caller theorem is conditional on the explicit unresolved native hash contract",
                                   "Execution follows the modeled ARM semantics without asynchronous interference",
                                   "Native symbol/source association, compiler, linker and ELF loader are trusted"],
                      exclusions=["Other callers and destructors, including Zeroizing Drop and spare capacity",
                                  "Native hash correctness, effects, termination and deeper hash-stack/heap cleanup",
                                  "Other copies, compiler spills, registers or stack outside the slice",
                                  "Failure, panic, abort, cancellation, signals and platform disposal",
                                  "Speculation, caches, physical remanence and whole-application security"])
        record["coverage"]["cleanup_suffix_trace_proved"] = "HMAC_CLEANUP_SUFFIX_SAFE" in statements
        if partial:
            record["caller_lemma_ranges"] = [
                {"theorem": name, "start_offset": start, "end_offset_exclusive": end}
                for name, (start, end) in CALLER_RANGES.items()
            ]
    except KeyboardInterrupt:
        record["failure"] = "Verification interrupted; no acceptance"
    except (RuntimeError, ValueError, OSError, subprocess.SubprocessError) as error:
        record["failure"] = str(error)
    finally:
        if lock is not None:
            lock.close()
        record["seconds"] = round(time.monotonic() - started, 3)
        record["logs"] = {path.name: sha(path) for path in logs if path.is_file()}
        temporary = out / "receipt.json.tmp"
        temporary.write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
        temporary.replace(receipt)
    print((f"Native cleanup proof passed: {record['certified_code_bytes']} helper/adapter bytes, "
           f"{record['conditional_caller_code_bytes']} conditional HMAC caller bytes.") if record["passed"]
          else "Native cleanup proof did not pass: " + record.get("failure", "unknown error"))
    return 0 if record["passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
