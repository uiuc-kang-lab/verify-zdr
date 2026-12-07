#!/usr/bin/env python3
"""Inventory byte and instruction changes from the fully qualified direct K/V ELF."""

import argparse
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
DIRECT = HERE.parent / "direct-kv"
sys.path.insert(0, str(DIRECT))
from check_numerical import integration
from kv_lifetime_machine import decoded


def compare(old, candidate):
    before = json.loads((DIRECT / "numerical-layout.json").read_text())
    base = json.loads((DIRECT / "layout.json").read_text())
    before.update(base["entries"])
    previous_native = json.loads((DIRECT / "native-evidence.json").read_text())
    before["memset"] = {
        "symbol": "memset",
        **previous_native["symbol_comparison"]["memset"]["candidate"],
    }
    after = json.loads((HERE / "layout.json").read_text())
    result = {}
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        old_dir = directory / "old"
        new_dir = directory / "new"
        old_dir.mkdir()
        new_dir.mkdir()
        integration.bind_code(old, old_dir, base["sha256"], before)
        integration.bind_code(candidate, new_dir, after["sha256"], after["entries"])
        for name, entry in before.items():
            new = after["entries"][name]
            a = (old_dir / (name + ".bin")).read_bytes()
            b = (new_dir / (name + ".bin")).read_bytes()
            row = {"previous": entry, "candidate": new, "identical_text": a == b}
            if len(a) == len(b):
                old_pc, new_pc = int(entry["pc"], 16), int(new["pc"], 16)
                x, y = decoded(a, old_pc), decoded(b, new_pc)
                changes = {
                    hex(i): [x[old_pc + i].mnemonic, y[new_pc + i].mnemonic]
                    for i in range(0, len(a), 4)
                    if a[i : i + 4] != b[i : i + 4]
                }
                row["changed_operations"] = changes
                row["differing_instructions"] = len(changes)
            result[name] = row
    return {
        "previous_elf": base["sha256"],
        "candidate_elf": after["sha256"],
        "symbols": result,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("previous", type=Path)
    p.add_argument("candidate", type=Path)
    args = p.parse_args()
    print(json.dumps(compare(args.previous, args.candidate), indent=2))
