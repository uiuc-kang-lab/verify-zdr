"""Reuse the pinned power-tagged Montgomery interpreter with the actual square-root exponent."""

import hashlib
import json
from pathlib import Path
import re
import sys
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "client-p384-field-inversion"))
import check_field_inversion as dep
from field_scan import Scan, P, BASE, POWER, MOD, CTX, MONT, OUT, buf
from decode_machine import constant, EXIT, require, storewords
from layout import abi, callee
from words import solve, conjunction

E = (P + 1) // 4
MORE = (
    "BN_MONT_CTX_new",
    "BN_MONT_CTX_set",
    "BN_mod_exp",
    "BN_mod_exp_mont_word",
    "BN_mul_word",
    "BN_div",
    "BN_mod_mul_montgomery",
    "BN_num_bits_word",
)


class FreshContext(Scan):
    """Each context read requires a successful matching setup and a live owner."""

    def __init__(self, *args):
        super().__init__(*args)
        self.context_ready = False

    def load(self, address, bits):
        if MONT <= address < MONT + 0x400 and hasattr(self, "context_ready"):
            require(self.context_ready, "read outside the fresh context lifetime")
        return super().load(address, bits)


class Sliding(FreshContext):
    def __init__(self, code, pcs, width, flags, top, storage):
        super().__init__(code, pcs, width, flags, False, top, storage)
        self.descriptor(POWER, 6, flags[0])
        storewords(self, buf(POWER), [constant(E >> (64 * i)) for i in range(6)])
        # Preserve the fully symbolic original flag word in every descriptor.
        from decode_machine import Value

        self.store(POWER + 20, Value(flags[0], 32, "flags0"))
        for i, v in enumerate((OUT, BASE, POWER, MOD, CTX, 0)):
            self.set(f"x{i}", v)
        # The caller already has an active scratch scope. The inherited pool
        # model uses depth 2 for the new frame relative to that outer scope.
        self.depth = 1
        self.created = False
        self.setup = False
        self.released = False

    def decoded(self, e, fixed):
        require(e == E and self.returned is None, "wrong computed exponent")
        self.returned = e
        self.grow(OUT, 6)
        from decode_machine import Value

        self.store(OUT + 8, constant(6 if fixed else self.topout, 32))
        self.store(OUT + 16, constant(0, 32))
        storewords(
            self, self.addr(self.load(OUT, 64)), [Value(i, 64, f"final{i}") for i in range(6)]
        )

    def hook(self, ignored, pc):
        name = self.names[pc]
        if name in MORE[:2] or name == "BN_MONT_CTX_free":
            if name == MORE[0]:
                require(not self.created, "duplicate owned context")
                self.created = True
                v = MONT
            elif name == MORE[1]:
                require(
                    self.created and not self.setup and self.args(3) == [MONT, MOD, CTX],
                    "wrong on-demand context",
                )
                self.setup = True
                v = 1
                self.context_ready = True
                self.context()
            else:
                require(self.setup and self.args(1) == [MONT], "wrong context freed")
                self.released = True
                self.context_ready = False
                v = 0
            callee(self, constant(v))
            return True
        if name == "bn_mod_exp_mont_fixed_top":
            require(
                any(self.flags_in)
                and self.args(6) == [OUT, BASE, POWER, MOD, CTX, 0]
                and self.exact(POWER) == E,
                "wrong fixed entry",
            )
            self.fixed = True
            self.decoded(E, True)
            callee(self, constant(1))
            return True
        return super().hook(ignored, pc)

    def result(self, solver):
        pc = self.pcs["BN_mod_exp_mont"]
        while pc != EXIT:
            require(self.steps < 90000, "unbounded regular scan")
            self.steps += 1
            pc = self.step(pc, self.hook)
        abi(self)
        require(
            self.depth == 1
            and self.read("w0") == constant(1, 32)
            and self.returned == E
            and self.fixed == any(self.flags_in)
            and self.norm == ([0x3A3DE0] if self.fixed else [])
            and (self.created, self.setup, self.released) == (not self.fixed,) * 3,
            "wrong power or cleanup",
        )
        from decode_machine import ldwords

        require(
            self.load(OUT + 8, 32) == constant(self.topout, 32)
            and self.load(OUT + 16, 32) == constant(0, 32)
            and [v.symbol for v in ldwords(self, self.addr(self.load(OUT, 64)), 6)]
            == [f"final{i}" for i in range(6)],
            "returned object lost its normalized residue",
        )
        if self.guards:
            pattern = r"\bt\d+\b"
            used = set(re.findall(pattern, " ".join(self.guards)))
            definitions = []
            for line in reversed(self.defs):
                if line.split()[1] in used:
                    definitions.append(line)
                    used.update(re.findall(pattern, line))
            solve(
                solver,
                "QF_BV",
                self.decls + list(reversed(definitions)),
                self.facts,
                conjunction(self.guards),
            )
        return dict(
            bit_reads=len(self.bitchecks),
            products=len(self.events),
            final_exponent=hex(self.returned),
            events_sha256=hashlib.sha256(
                json.dumps(self.events, separators=(",", ":")).encode()
            ).hexdigest(),
        )


def linked(path):
    with patch.object(dep.base, "FUNCS", tuple(dict.fromkeys((*dep.SYMBOLS, *MORE)))):
        entries, code = dep.base.linked(path)
    return entries, code, {k: int(v["pc"], 16) for k, v in entries.items()}


def run(path, solver):
    from itertools import product

    entries, code, pcs = linked(path)
    classes = 0
    scans = {}
    # Different physical widths, flag triples, storage shapes and returned
    # normalized widths are exercised explicitly. The slow unflagged scan
    # returns its result directly from the verified final decoder.
    for flags in product((0, 4), repeat=3):
        widths = range(1 if any(flags) else 2, 7)
        for width in widths:
            for storage in range(3):
                tops = range(1, 7)
                for top in tops:
                    result = Sliding(code, pcs, width, flags, top, storage).result(solver)
                    key = "flagged" if any(flags) else "ordinary"
                    if scans.setdefault(key, result) != result:
                        raise ValueError("input width changed the exponent schedule")
                    classes += 1
    from pooled_flags import verify

    pool = verify(code, pcs, entries["BN_CTX_get"]["bytes"], solver)
    return dict(cases=classes, scans=scans, pooled_flags=pool)


if __name__ == "__main__":
    print(json.dumps(run(Path(sys.argv[1]), Path(sys.argv[2])), sort_keys=True))
