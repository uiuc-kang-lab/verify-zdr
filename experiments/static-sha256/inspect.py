#!/usr/bin/env python3
"""Inventory the two linked AArch64 HMAC implementations. Run with Python 3.10+."""
import argparse
from collections import Counter
import hashlib
from pathlib import Path
import re
import struct
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "proof/native-wipe"))
import elf


def require(value, description):
    if not value:
        raise ValueError(description)


class Image:
    def __init__(self, path):
        self.data = path.read_bytes()
        self.symbols, self.segments = elf.machine.symbols(self.data)
        require(struct.unpack_from("<H", self.data, 18)[0] == 183, "expected ELF for AArch64")
        names = subprocess.run(
            ["c++filt", "-s", "rust"], check=True, text=True, capture_output=True,
            input="\n".join(s["symbol"] for s in self.symbols) + "\n",
        ).stdout.splitlines()
        require(len(names) == len(self.symbols), "incomplete symbol demangling")
        self.by_address = {}
        for symbol, name in zip(self.symbols, names):
            symbol["name"] = re.sub(r"\[[0-9a-f]+\]", "", name)
            self.by_address[symbol["address"]] = symbol["name"]
        print(path.name, hashlib.sha256(self.data).hexdigest())

    def one(self, pattern):
        hits = [s for s in self.symbols if re.fullmatch(pattern, s["name"])]
        require(len(hits) == 1, f"expected exactly one function for {pattern}, got {len(hits)}")
        return hits[0]

    def words(self, symbol):
        address, length = symbol["address"], symbol["size"]
        segment = next(s for s in self.segments if s["address"] <= address
                       and address + length <= s["address"] + s["file_bytes"])
        offset = segment["file_offset"] + address - segment["address"]
        return struct.iter_unpack("<I", self.data[offset:offset + length])

    def branches(self, symbol):
        start = symbol["address"]
        for i, (word,) in enumerate(self.words(symbol)):
            offset = 4 * i
            if word & 0x7c000000 == 0x14000000:
                op, bits, shift = ("BL" if word & 0x80000000 else "B"), 26, 0
            elif word & 0xff000010 == 0x54000000:
                op, bits, shift = "B.cond", 19, 5
            elif word & 0x7e000000 == 0x34000000:
                op, bits, shift = "CBNZ" if word & 0x1000000 else "CBZ", 19, 5
            elif word & 0x7e000000 == 0x36000000:
                op, bits, shift = "TBNZ" if word & 0x1000000 else "TBZ", 14, 5
            elif word & 0xfffffc1f in (0xd61f0000, 0xd63f0000):
                yield offset, ("BR" if word & 0xfffffc1f == 0xd61f0000 else "BLR"), f"x{word >> 5 & 31}"
                continue
            else:
                continue
            immediate = (word >> shift) & ((1 << bits) - 1)
            if immediate & (1 << (bits - 1)):
                immediate -= 1 << bits
            target = start + offset + 4 * immediate
            if not start <= target < start + symbol["size"]:
                yield offset, op, self.by_address.get(target, hex(target))



def inventory(old, new):
    hmac = r"confined_boundary::noise_nk::hmac::<confined_tee::noise::Primitives"
    old_hmac = old.one(hmac + ">")
    adapter = old.one(r"<confined_tee::noise::Primitives as confined_boundary::noise_nk::Primitives>::hash")
    baseline_calls = [(i, op) for i, op, name in old.branches(old_hmac) if name == adapter["name"]]
    baseline_slots = [(i, op, reg) for i, op, reg in old.branches(adapter) if op in ("BR", "BLR")]
    require(len(baseline_calls) == 2 and all(op == "BL" for _, op in baseline_calls), "baseline HMAC calls")
    require(len(baseline_slots) == 4 and all(op == "BLR" for _, op, _ in baseline_slots), "baseline adapter slots")
    print("Baseline HMAC", old_hmac["size"], "bytes, hash calls", baseline_calls)
    print("Baseline adapter", adapter["size"], "bytes, indirect branches", baseline_slots)

    concrete = r"snow::resolvers::default::HashSHA256"
    linked = new.one(hmac + "<" + concrete + ">>")
    method = rf"<{concrete} as snow::types::Hash>::(reset|input|result)"
    static_adapter = new.one(r"<confined_tee::noise::Primitives<" + concrete
                             + r"> as confined_boundary::noise_nk::Primitives>::hash")
    clear = "confined_tee::memory::clear_bytes"
    hmac_calls = list(new.branches(linked))
    require([(op, name) for _, op, name in hmac_calls] ==
            [("BL", static_adapter["name"])] * 2 + [("BL", clear)] * 2, "candidate HMAC call targets")
    calls = list(new.branches(static_adapter))
    expected_methods = ["reset", "input", "input", "result"]
    expected = [("BL", f"<{concrete} as snow::types::Hash>::{name}") for name in expected_methods]
    require([(op, name) for _, op, name in calls] == expected, "candidate adapter changed")
    for label, symbol in (("HMAC", linked), ("adapter", static_adapter)):
        code = b"".join(struct.pack("<I", word) for (word,) in new.words(symbol))
        print("Candidate", label, "code SHA-256", hashlib.sha256(code).hexdigest())
    print("Candidate HMAC", linked["size"], "bytes, adapter/clear calls", [i for i, _, _ in hmac_calls])
    print("Candidate adapter", static_adapter["size"], "bytes, SHA calls",
          [(i, op, name.split("::")[-1]) for i, op, name in calls])
    # Assert the scratch byte-zero runs at their observed offsets. The selected
    # target uses STRB WZR,[SP,#byte] and STURB WZR,[X29,#signed_byte].
    for routine, begin, opcode, stride, description in [
        (static_adapter, 120, 0x390003ff, 1 << 10, "adapter SP[0..32)"),
        (linked, 140, 0x381e03bf, 1 << 12, "HMAC FP[-32..0)"),
    ]:
        words = [word for (word,) in new.words(routine)]
        require(words[begin // 4:begin // 4 + 32] == [opcode + stride * i for i in range(32)],
                f"{description} zero stores changed")
        print(description, "32 byte-zero stores at offsets", begin, "through", begin + 124)

    print("Linked checked-boundary functions with direct adapter or SHA calls")
    for symbol in sorted(new.symbols, key=lambda s: s["address"]):
        if "confined_boundary::" not in symbol["name"] or "HashSHA256" not in symbol["name"]:
            continue
        targets = Counter()
        for _, _, name in new.branches(symbol):
            if name == static_adapter["name"]:
                targets["adapter"] += 1
            elif hit := re.fullmatch(method, name):
                targets[hit[1]] += 1
        if targets:
            print(symbol["name"], dict(targets))

    print("Branches out of the concrete hash routines and normal-path callees")
    rows = [new.one(method.replace("(reset|input|result)", m)) for m in ("reset", "input", "result")]
    rows += [new.one(p) for p in (r"sha2::sha256::compress256", "memcpy", "memset")]
    compress = "sha2::sha256::compress256"
    expected_targets = [
        [],
        ["memcpy", "memcpy", compress, compress, "memcpy"],
        ["memset", compress, compress, "core::slice::index::slice_index_fail"],
        [], [], [],
    ]
    for symbol, targets in zip(rows, expected_targets):
        branches = list(new.branches(symbol))
        print(symbol["name"], symbol["size"], "bytes", branches)
        require([(op, name) for _, op, name in branches] == [("BL", target) for target in targets],
                f"calls or branches changed in {symbol['name']}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    inventory(Image(args.baseline), Image(args.candidate))
