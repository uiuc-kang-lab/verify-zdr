"""Replay the six-word gather schedule with the actual root exponent and a null input context."""

import ctypes
import hashlib
import json
from pathlib import Path
import runpy
import sys
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
WINDOW = HERE.parent / "client-p384-inverse-window"
sys.path.insert(0, str(WINDOW))
parent = runpy.run_path(str(WINDOW / "check.py"), run_name="p384_root_fixed_dependency")
import schedule as sc
from dispatch import P

E = (P + 1) // 4
OPS = ("BN_MONT_CTX_new", "BN_MONT_CTX_set", "BN_MONT_CTX_free")


class Fixed(sc.Runner):
    def __init__(self, ops, symbols, rom, align):
        super().__init__(ops, symbols, P, rom, align)
        self.r["x5"] = 0
        self.owned = False
        self.ready = False
        self.context_events = []
        for i in range(6):
            self.write_int(sc.POWER + 128 + 8 * i, (E >> (64 * i)) & sc.MASK, 8)

    def memory(self, address, size, value=None):
        if isinstance(address, int) and sc.MONT <= address < sc.MONT + 0x400:
            sc.need(self.ready, "read or write outside the fresh context lifetime")
        return super().memory(address, size, value)

    def call_routine(self, pc, name):
        if name not in OPS:
            return super().call_routine(pc, name)
        result = 1
        if name == OPS[0]:
            sc.need(not self.owned, "duplicate context")
            self.owned = True
            result = sc.MONT
        elif name == OPS[1]:
            sc.need(
                self.owned and [self.get(f"x{i}") for i in range(3)] == [sc.MONT, sc.MOD, sc.CTX],
                "wrong field context setup",
            )
            self.ready = True
        else:
            sc.need(self.owned and self.get("x0") == sc.MONT, "released another context")
            self.owned = False
            self.ready = False
        # Failure cuts fork a shallow copy; exclude their cleanup from the
        # successful execution's evidence.
        if not self.failing:
            self.context_events = self.context_events + [(pc, name)]
        for i in range(19):
            self.r[f"x{i}"] = sc.Unknown("context_volatile_" + str(i))
        self.r["x30"] = sc.Unknown("context_link")
        self.r["d0"] = sc.Unknown("context_simd")
        self.flags = None
        self.set("x0", result)

    def result(self):
        self.execute(sc.EXP)
        sc.need(
            self.get("w0") == 1
            and self.get("sp") == self.initial_sp
            and self.scope == 0
            and self.clear == 1
            and self.table_checked
            and self.output == E
            and not self.owned,
            "bad fixed result",
        )
        sc.need([n for _, n in self.context_events] == list(OPS), "fresh context lifetime")
        self.validate_chain()
        digits = [E >> 380, *[(E >> i) & 31 for i in range(375, -1, -5)]]
        sc.need(
            self.bit_positions == list(range(375, -1, -5))
            and self.gathers == digits
            and self.core_calls == 486,
            "wrong fixed exponent windows",
        )
        return dict(
            digits=digits,
            windows=len(digits),
            products=self.core_calls,
            failures=self.failure_cuts,
            context_calls=[hex(pc) for pc, _ in self.context_events],
            tables=32,
            products_and_reads_sha256=hashlib.sha256(
                json.dumps(self.events, separators=(",", ":")).encode()
            ).hexdigest(),
        )


def run(path):
    ctypes.CDLL("libLLVM.so.19.1")
    (library,) = {
        Path(line.split()[-1])
        for line in Path("/proc/self/maps").read_text().splitlines()
        if "libLLVM" in line
    }
    with library.open("rb") as stream:
        digest = hashlib.file_digest(stream, "sha256").hexdigest()
    sc.need(
        digest == "3523f50f635d2a1ea47518a392451f2854b92823ceaf1345fb806099dd1a3b8a",
        "wrong decoder",
    )
    data, _, _ = parent["selected"](path)
    with patch.dict(parent["linked"].__globals__, {"LEAVES": (*sc.LEAVES, *OPS)}):
        src, rom = parent["linked"](data)
    ops = parent["code"](src)
    outcomes = [Fixed(ops, src, rom, a).result() for a in (0, 16, 32, 48)]
    sc.need(all(item == outcomes[0] for item in outcomes), "stack alignment changed fixed power")
    changed = Fixed(ops, src, rom, 0)
    changed.write_int(sc.POWER + 128, (E & sc.MASK) ^ 1, 8)
    try:
        changed.result()
    except ValueError as error:
        if str(error) != "bad fixed result":
            raise
    else:
        raise ValueError("accepted the wrong exponent in the original fixed-window path")
    return dict(
        **outcomes[0],
        alignments=[0, 16, 32, 48],
        decoder_sha256=digest,
        rejected_exponent_control="flip low bit of actual exponent",
    )


if __name__ == "__main__":
    print(json.dumps(run(Path(sys.argv[1])), sort_keys=True))
