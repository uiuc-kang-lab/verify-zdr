#!/usr/bin/env python3
"""Replay the linked SHA-256, Noise HMAC/HKDF and X25519 input proofs in HOL Light."""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import sys
import tempfile

import prepare_reset

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "proof/native-wipe"))
import check as native

LAYOUT = HERE / "integration-layout.json"
SOURCES = (
    "bounded_memory.ml", "compress_frame.ml", "sha256_spec.ml", "compress_digest.ml",
    "compress_blocks.ml", "sha_methods.ml", "sha_methods_compose.ml",
    "sha_methods_input.ml", "sha_methods_large.ml", "sha_methods_frame.ml",
    "sha_methods_padding.ml", "sha_result.ml",
    "hash_candidate.ml", "hmac_candidate.ml", "hmac_sha256.ml", "hmac_sha256_native.ml", "entry_example.ml",
    "memcpy_value.ml", "sha256_stream_spec.ml", "reset_stream.ml", "stream_input.ml", "stream_partial.ml",
    "stream_refill.ml", "stream_update.ml", "hash_native_input.ml", "final_padding_value.ml", "result_bytes.ml",
    "result_digest.ml", "hash_native_result.ml",
    "cleanup_trace.ml", "hash_adapter_value.ml", "hash_value_domain.ml",
    "hmac_value_domain.ml", "hmac_pad_values.ml", "hmac_reference.ml", "hmac_caller_value.ml",
    "hash_native.ml", "hmac_native_value.ml", "hmac_value_abi.ml", "hmac_value_example.ml",
    "hkdf_caller_domain.ml", "hkdf_write.ml", "hkdf_schedule.ml", "hkdf_write_native.ml",
    "hkdf_read.ml", "hkdf_read_native.ml", "hkdf_split.ml", "hkdf_split_native.ml", "hkdf_split_return.ml",
    "dalek_peer.ml", "dalek_scalar.ml", "dalek_seed_distribution.ml",
)
THEOREMS = (
    "CLEAR_BYTES_SUBROUTINE_CORRECT", "CANDIDATE_SHA256_RESET_SUBROUTINE",
    "CANDIDATE_MEMCPY_BOUNDED_FRAME", "CANDIDATE_MEMSET_BOUNDED_FRAME",
    "CANDIDATE_COMPRESS_ROUND", "CANDIDATE_COMPRESS_SUBROUTINE_FRAME",
    "SHA256_COMPRESS_ABC", "CANDIDATE_SHA256_BLOCK_ROUND", "CANDIDATE_SHA256_COMPRESS_ONE_BLOCK",
    "CANDIDATE_SHA256_COMPRESS_BLOCKS_CORE", "CANDIDATE_SHA256_COMPRESS_BLOCKS",
    "SHA256_CHAIN_TWO_BLOCK_EXAMPLE",
    "SHA_RESULT_32_SKIPS_PANIC", "SHA_RESULT_NORMAL_RETURN",
    "SHA_INPUT_SHORT_SUBROUTINE", "SHA_INPUT_EMPTY_LARGE_SUBROUTINE",
    "CANDIDATE_SHA_INPUT_EMPTY_SUBROUTINE", "SHA_RESULT_SUBROUTINE",
    "SHA_INPUT_SHORT_RETURNS", "SHA_INPUT_BLOCKS_RETURN", "SHA_INPUT_SHORT_MEMCPY_CALL",
    "CANDIDATE_HASH_RESET_CALL", "CANDIDATE_HASH_LEFT_CALL", "CANDIDATE_HASH_RIGHT_CALL",
    "CANDIDATE_HASH_RESULT_CALL", "CANDIDATE_HASH_RETURN", "CANDIDATE_HASH_SUBROUTINE",
    "CANDIDATE_HMAC_SUBROUTINE_PADS_ZERO", "CANDIDATE_SHA256_HMAC_SUBROUTINE",
    "CANDIDATE_SHA256_HMAC_FIXED_DOMAIN", "CANDIDATE_SHA256_HMAC_NATIVE",
    "CANDIDATE_HMAC_ENTRY_INHABITED", "CANDIDATE_HMAC_120_BYTE_EXECUTION",
    "CANDIDATE_MEMCPY_BOUNDED_COPY", "CANDIDATE_MEMSET_BOUNDED_ZERO",
    "SHA256_STREAM_UPDATE", "SHA256_FINAL_FROM_PREFIX", "SHA256_MESSAGE_PADDED_RESULT",
    "CANDIDATE_SHA256_INPUT_EMPTY_CORRECT", "CANDIDATE_SHA256_INPUT_APPEND_SHORT",
    "CANDIDATE_SHA256_INPUT_TAIL_CORRECT", "SHA_RESULT_PAD_MARKER_LENGTH", "SHA_RESULT_PAD_BUFFER",
    "SHA_RESULT_ONE_BLOCK_VALUE", "SHA_RESULT_SECOND_BLOCK_VALUE", "SHA256_DIGEST_VALUE",
    "SHA_RESULT_POSTCOMPRESS_BYTES", "CANDIDATE_SHA256_RESULT_BLOCK_BYTES",
    "CANDIDATE_SHA256_RESULT_PADDED_BYTES", "CANDIDATE_SHA256_RESULT_DIGEST",
    "CANDIDATE_HASH_DIGEST_SCRUB_LOADS", "CANDIDATE_HMAC_DIGEST_SCRUB_LOADS",
    "CANDIDATE_HMAC_POSTHASH_CLEANUP_LOADS", "CANDIDATE_HMAC_PAD_BYTE",
    "CANDIDATE_HMAC_FIRST_HASH_PAD_VALUES", "CANDIDATE_HMAC_SECOND_HASH_PAD_VALUES",
    "CANDIDATE_DALEK_PEER_DECODE", "CANDIDATE_DALEK_PEER_RED", "CANDIDATE_DALEK_CLAMP_CALL",
    "CANDIDATE_DALEK_INPUTS", "DALEK_CLAMP_PREIMAGES", "CANDIDATE_DALEK_CLAMP_32_TO_1",
    "CANDIDATE_SHA256_RESET_STREAM_STATE", "SHA256_STANDARD_IV_RESTART",
    "SHA256_MESSAGE_EMPTY", "SHA256_MESSAGE_ABC",
    "CANDIDATE_SHA256_RESULT_MESSAGE", "CANDIDATE_HASH_RETURN_VALUE_LOADS",
    "CANDIDATE_SHA256_INPUT_REFILL_PREFIX", "CANDIDATE_SHA256_INPUT_REFILL_CORRECT",
    "CANDIDATE_HASH_INPUT_MESSAGE_NATIVE", "SHA256_MESSAGE_BLOCK_DECOMPOSITION",
    "CANDIDATE_SHA256_RESULT_MESSAGE_ABI", "CANDIDATE_HASH_RESULT_MESSAGE_NATIVE",
    "CANDIDATE_SHA256_INPUT_UPDATE", "CANDIDATE_HASH_VALUE_DOMAIN_STABLE",
    "CANDIDATE_HMAC_HASH_VALUE_LAYOUTS", "CANDIDATE_HMAC_VALUE_DOMAIN_STABLE",
    "CANDIDATE_HMAC_HASH_VALUE_DOMAIN", "NOISE_HMAC_SHA256_BOUND", "NOISE_HMAC_SHA256_RFC4231_1",
    "NOISE_HKDF_SHA256_RFC5869_A3", "CANDIDATE_HMAC_CALLER_DIGEST", "CANDIDATE_HKDF_WRITE_EXTRACT_CALL",
    "CANDIDATE_HKDF_WRITE_EXPAND1_CALL", "CANDIDATE_HKDF_WRITE_EXPAND2_CALL", "CANDIDATE_HKDF_WRITE_LINKED_CALLS",
    "CANDIDATE_HASH_MESSAGE", "CANDIDATE_HMAC_SHA256_VALUE",
    "CANDIDATE_HMAC_RFC4231_GEOMETRY", "CANDIDATE_HMAC_RFC4231_ENTRY_INHABITED", "CANDIDATE_HMAC_RFC4231_EXECUTION",
    "CANDIDATE_HKDF_HMAC_DOMAIN_STABLE", "CANDIDATE_HMAC_SHA256_VALUE_ABI", "CANDIDATE_HKDF_HMAC_NATIVE_CALL",
    "CANDIDATE_HKDF_CALLER_DOMAIN_STABLE", "CANDIDATE_HKDF_WRITE_SCHEDULE",
    "CANDIDATE_HKDF_WRITE_NATIVE", "CANDIDATE_SPLIT_EXTRACT_CALL",
    "CANDIDATE_SPLIT_EXPAND1_CALL", "CANDIDATE_SPLIT_EXPAND2_CALL",
    "CANDIDATE_SPLIT_HKDF_NATIVE", "CANDIDATE_SPLIT_ORDERED_KEYS", "CANDIDATE_SPLIT_RETIRE_STATE",
    "CANDIDATE_SPLIT_RETURN", "CANDIDATE_NOISE_SPLIT_NATIVE",
    "CANDIDATE_HKDF_READ_EXTRACT_CALL", "CANDIDATE_HKDF_READ_EXPAND1_CALL", "CANDIDATE_HKDF_READ_EXPAND2_CALL",
    "CANDIDATE_HKDF_READ_LINKED_CALLS", "CANDIDATE_HKDF_READ_SCHEDULE", "CANDIDATE_HKDF_READ_NATIVE",
)
VARIABLES = {"clear": "ZDR_CLEAR_BYTES_BIN", "hmac": "ZDR_CAND_HMAC_BIN",
             "hash": "ZDR_CAND_HASH_BIN", "input": "ZDR_CAND_INPUT_BIN",
             "result": "ZDR_CAND_RESULT_BIN", "memcpy": "ZDR_CAND_MEMCPY_BIN",
             "memset": "ZDR_CAND_MEMSET_BIN", "compress256": "ZDR_CAND_COMPRESS_BIN",
             "dalek_mul": "ZDR_CAND_DALEK_MUL_BIN", "dalek_clamp": "ZDR_CAND_DALEK_CLAMP_BIN",
             "write_handshake": "ZDR_CAND_WRITE_HANDSHAKE_BIN", "split": "ZDR_CAND_SPLIT_BIN",
             "read_handshake": "ZDR_CAND_READ_HANDSHAKE_BIN"}


def bind_code(artifact, work, expected, layout):
    data = artifact.read_bytes()
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError("candidate ELF SHA-256 differs from the selected image")
    native.elf.machine.pilot.elf_words(data, {})
    symbols, _ = native.elf.machine.symbols(data)
    if struct.unpack_from("<HH", data, 16) != (2, 183):
        raise ValueError("expected a fixed-address AArch64 executable")
    for name, item in layout.items():
        pc = int(item["pc"], 16)
        names = [item["symbol"], *item.get("aliases", ())]
        expected_symbols = sorted((name, pc, item["bytes"]) for name in names)
        bound_symbols = sorted((s["symbol"], s["address"], s["size"]) for s in symbols
                               if s["address"] == pc or s["symbol"] in names)
        if len(set(names)) != len(names) or bound_symbols != expected_symbols:
            raise ValueError(f"wrong symbol, alias, address or size for {name}")
        blob = work / (name + ".bin")
        blob.write_bytes(native.elf._linked_data(data, pc, item["bytes"], 5))
        if native.sha(blob) != item["sha256"]:
            raise ValueError(f"unexpected linked instructions for {name}")
    return data


def bind(artifact, work, expected):
    layout = json.loads(LAYOUT.read_text())
    data = bind_code(artifact, work, expected, layout)
    prepare_sha_inputs(artifact, data, work, expected)
    return layout


def prepare_sha_inputs(artifact, data, work, expected):
    # The result routine loads this lane-shift table for the final two vector stores.
    shifts = native.elf._linked_data(data, 0x200600, 16, 4)
    if shifts != struct.pack("<4i", 0, -8, -16, -24):
        raise ValueError("unexpected linked SHA-256 serialization table")
    (work / "result_shifts.bin").write_bytes(shifts)
    prepare_reset.prepare(artifact, work, expected)


def write_clear_proof(work):
    # Reuse the production helper proof. The candidate calls the helper directly.
    split = "(* Actual Noise Primitives::wipe adapter"
    original = (ROOT / "proof/native-wipe/clear_bytes.ml").read_text()
    if original.count(split) != 1:
        raise ValueError("unrecognized clear_bytes proof boundary")
    clear = work / "clear_leaf.ml"
    clear.write_text(original.split(split)[0])
    return clear


def replay(artifact, tools, work, expected, fetch, timeout):
    proof_sources = [HERE / name for name in SOURCES]
    inputs = [Path(__file__), LAYOUT, HERE / "prepare_reset.py", *proof_sources,
              ROOT / "proof/native-wipe/clear_bytes.ml", ROOT / "proof/native-wipe/hash_adapter.ml",
              ROOT / "proof/native-wipe/check.py", ROOT / "proof/native-wipe/elf.py",
              ROOT / "proof/machine/check.py", ROOT / "proof/compiler-pilot/check.py", ROOT / "proof/crypto-pilot/check.py",
              ROOT / "proof/crypto-reuse/curves/check.py", ROOT / "proof/crypto-reuse/curves/lock.json"]
    files = {str(p): native.sha(p) for p in [artifact, Path(sys.executable).resolve(), *inputs]}
    layout = bind(artifact, work, expected)
    clear = write_clear_proof(work)
    generated = [clear, work / "reset.ml", work / "binding.json", *work.glob("*.bin")]
    files.update({str(p): native.sha(p) for p in generated})
    sources = [clear, work / "reset.ml", *proof_sources]
    record = replay_kernel(tools, work, fetch, timeout, files, sources, THEOREMS, VARIABLES)
    statements = record["theorems"]
    for name in ("CANDIDATE_SHA256_HMAC_NATIVE", "CANDIDATE_SHA256_INPUT_UPDATE",
                 "CANDIDATE_SHA256_RESULT_MESSAGE", "CANDIDATE_HASH_MESSAGE", "CANDIDATE_HMAC_SHA256_VALUE",
                 "CANDIDATE_HMAC_POSTHASH_CLEANUP_LOADS", "CANDIDATE_HKDF_WRITE_NATIVE", "CANDIDATE_HKDF_READ_NATIVE",
                 "CANDIDATE_NOISE_SPLIT_NATIVE", "CANDIDATE_DALEK_INPUTS", "CANDIDATE_DALEK_CLAMP_32_TO_1"):
        if statements[name].count("ensures arm") != 1:
            raise ValueError(f"{name} must contain a single machine execution judgment")
    record.update(elf_sha256=expected, layout=layout, sha_digest_correctness=True,
                  hmac_sha256_digest_correctness=True, sha256_single_block_compression=True,
                  sha256_multiblock_compression=True, sha256_finalizer_message_digest=True,
                  hmac_posthash_cleanup_loads=True, x25519_input_preparation=True,
                  noise_handshake_hkdf=True, noise_split_hkdf=True)
    return record


def replay_kernel(tools, work, fetch, timeout, files, sources, theorems, variables, model=None):
    driver = work / "input.ml"
    driver.write_text("".join(f"loadt {json.dumps(str(p))};;\n"
                              for p in sources)
                      + "List.iter (fun th -> if frees(concl th) <> [] then failwith "
                        '"free theorem variable") [' + "; ".join(theorems) + "];;\n"
                      + native.proof_footer(theorems))
    files[str(driver)] = native.sha(driver)
    paths, before = native.source_inventory(tools, fetch)
    hol, s2n = paths["hol_light"], paths["s2n_bignum"]
    env = native.environment(hol)
    env.update({v: str(work / (k + ".bin")) for k, v in variables.items()})
    commands = {}
    for name in ("make", "ocaml", "ocamlc", "ocamlopt", "ocamlopt.byte", "ocamlmktop", "ocamlfind",
                 "camlp5", "camlp5r"):
        path = shutil.which(name)
        if not path:
            raise ValueError(f"missing command {name}")
        commands[name] = dict(command=name, invocation_path=path, path=str(Path(path).resolve()), sha256=native.sha(path))
    env["OCAMLFIND_COMMANDS"] = " ".join(k+"="+commands[k]["path"] for k in ("ocamlc","ocamlopt","ocamlmktop"))
    def run(name, cwd, cmd):
        native.reuse.run(cmd, cwd, env, work / (name + ".log"), timeout)
    if model:
        s2n, model_inventory = model.prepare(s2n, before["s2n_bignum"], work, run)
    run("hol-clean", hol, ["make", "clean"])
    run("hol-build", hol, ["make", "HOLLIGHT_USE_MODULE=1", "hol.sh", "hol_lib.cmxa"])
    expanded, compiled, executable = [work / n for n in ("proof.ml", "proof.cmx", "proof.native")]
    for p in (hol / "hol_lib.cmxa", hol / "hol_lib.a", hol / "pa_j.cmo", hol / "hol.sh"):
        files[str(p)] = native.sha(p)
    run("inline", s2n, ["ocaml", str(hol / "inline_load.ml"), str(driver), str(expanded)])
    files[str(expanded)] = native.sha(expanded)
    run("compile", s2n, [str(hol / "hol.sh"), "compile", str(expanded), "-o", str(compiled), "-w", "-a"])
    files[str(compiled)] = native.sha(compiled)
    run("link", s2n, [str(hol / "hol.sh"), "link", str(compiled), "-o", str(executable)])
    files[str(executable)] = native.sha(executable)
    run("kernel", s2n, [str(executable)])
    statements = native.validate_log((work / "kernel.log").read_text(), theorems)
    _, after = native.source_inventory(tools)
    for name in before:
        for k in ("archive_sha256", "source_sha256", "allowed_generated_files"):
            if before[name][k] != after[name][k]:
                raise ValueError("upstream proof inputs changed")
    if model:
        model.verify(s2n, model_inventory)
    native.check_tools(commands)
    native.check_unchanged({}, {}, files)
    return dict(passed=True, theorems=statements, upstream=before, tools=commands,
                verified_files=files, logs={p.name: native.sha(p) for p in work.glob("*.log")},
                whole_application=False)


def run_cli(replay_fn, description, default_output, default_sha256=prepare_reset.RECORDED):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--tools", type=Path, required=True, help="pinned HOL Light and s2n-bignum archives and trees")
    parser.add_argument("--output", type=Path, default=default_output)
    parser.add_argument("--sha256", default=default_sha256, help="explicit ELF identity for this linked layout")
    parser.add_argument("--timeout-seconds", type=int, default=3600)
    parser.add_argument("--fetch", action="store_true")
    args = parser.parse_args()
    out, tools = args.output.resolve(), args.tools.resolve()
    if out.is_relative_to(tools) or tools.is_relative_to(out) or args.timeout_seconds <= 0:
        parser.error("choose separate output and tool directories and a positive timeout")
    out.mkdir(parents=True, exist_ok=True)
    tools.mkdir(parents=True, exist_ok=True)
    with (tools / ".native-wipe.lock").open("a") as lock, (out / ".integration.lock").open("a") as output_lock:
        for handle in (lock, output_lock):
            fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
        receipt = out / "receipt.json"
        receipt.unlink(missing_ok=True)
        work = Path(tempfile.mkdtemp(prefix="proof-", dir=out))
        try:
            record = replay_fn(args.elf.resolve(), tools, work, args.sha256, args.fetch, args.timeout_seconds)
        except (OSError, RuntimeError, ValueError, KeyboardInterrupt) as error:
            record = dict(passed=False, error=str(error), work=str(work))
        temp = receipt.with_suffix(".tmp")
        temp.write_text(json.dumps(record, indent=2) + "\n")
        os.replace(temp, receipt)
    print(f"Candidate proof {'passed' if record['passed'] else 'failed'}: {receipt}", flush=True)
    return 0 if record["passed"] else 1


def main():
    return run_cli(replay, __doc__, ROOT / "target/static-sha256-integration")


if __name__ == "__main__":
    sys.exit(main())
