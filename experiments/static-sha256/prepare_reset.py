#!/usr/bin/env python3
"""Bind the original reset proof to linked candidate bytes and the SHA-256 IV."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "proof/native-wipe"))
import elf

RECORDED = "dbba84e4c17c22c175e27686d6065210f7401ea0ff3ccf873e4cfa6e14aaf07d"
SYMBOL = "_RNvXs5_NtNtCs1f98MnNkBTk_4snow9resolvers7defaultNtB5_10HashSHA256NtNtB9_5types4Hash5reset"
IV = (0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19)


def prepare(path, out, expected):
    image = path.read_bytes()
    if hashlib.sha256(image).hexdigest() != expected:
        raise ValueError("ELF SHA-256 differs from selected artifact")
    symbols, _ = elf.machine.symbols(image)
    if struct.unpack_from("<HH", image, 16) != (2, 183):
        raise ValueError("expected a fixed-address AArch64 executable")
    reset, = [s for s in symbols if s["symbol"] == SYMBOL and s["size"] == 36]
    pc = reset["address"]
    code = elf._linked_data(image, pc, 36, 5)
    words = struct.unpack("<9I", code)
    page, add = words[:2]
    if page & 0x9f00001f != 0x90000008 or add & 0xffc003ff != 0x91000108:
        raise ValueError("expected ADRP X8 and unshifted ADD X8,X8")
    displacement = ((page >> 29) & 3) | (((page >> 5) & 0x7ffff) << 2)
    if displacement & (1 << 20):
        displacement -= 1 << 21
    iv = (pc & ~4095) + 4096 * displacement + ((add >> 10) & 4095)
    if struct.unpack("<8I", elf._linked_data(image, iv, 32, 4)) != IV:
        raise ValueError("wrong linked SHA-256 IV")

    source = (ROOT / "proof/native-wipe/hash_adapter.ml").read_text()
    proof = source[source.index("let sha256_reset_mc ="):]
    old = (0x90ffb608, 0x913c4108, 0x6f00e400, 0xad400901, 0xad000801, 0xad010000,
           0xad020000, 0x3c859000, 0xd65f03c0)
    if words[2:] != old[2:]:
        raise ValueError("reset instruction body changed")
    out.mkdir(parents=True, exist_ok=True)
    blob = (out / "reset.bin").resolve()
    blob.write_bytes(code)
    changes = {
        '(Sys.getenv "ZDR_HASH_RESET_BIN")': json.dumps(str(blob)),
        "; ".join(map(hex, old)): "; ".join(map(hex, words)),
        "0xb420c4": hex(pc), "0x202f10": hex(iv), "0x202f20": hex(iv + 16),
        "SHA256_RESET_SUBROUTINE": "CANDIDATE_SHA256_RESET_SUBROUTINE",
    }
    for previous, replacement in changes.items():
        if proof.count(previous) != 1:
            raise ValueError(f"reset proof template changed at {previous}")
        proof = proof.replace(previous, replacement)
    proof += '''
let () =
  if hyp CANDIDATE_SHA256_RESET_SUBROUTINE <> [] then failwith "open reset theorem";
  Hol_lib.check_axioms ();
  print_thm CANDIDATE_SHA256_RESET_SUBROUTINE;
  print_newline ();
  print_endline "CANDIDATE_SHA256_RESET_KERNEL_OK";;
'''
    (out / "reset.ml").write_text(proof)
    (out / "input.ml").write_text('needs "arm/proofs/base.ml";;\n' +
        'loadt ' + json.dumps(str((out / "reset.ml").resolve())) + ';;\n')
    record = {"elf_sha256": expected, "symbol": SYMBOL, "pc": hex(pc), "iv_address": hex(iv),
              "words": [hex(w) for w in words], "iv_u32": [hex(w) for w in IV]}
    (out / "binding.json").write_text(json.dumps(record, indent=2) + "\n")
    print(json.dumps(record))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--sha256", default=RECORDED, help="explicitly select a different local build")
    args = parser.parse_args()
    prepare(args.elf, args.out, args.sha256)
