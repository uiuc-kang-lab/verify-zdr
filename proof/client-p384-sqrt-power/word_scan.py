"""Uniform execution over exact integer intervals for the native single-word base route."""

from collections import Counter
import hashlib
import json
from sliding import FreshContext, E, POWER, MOD, CTX, MONT, OUT, buf
from decode_machine import Value, constant, storewords, require, EXIT
from layout import abi, callee

LIMIT = 1 << 64
MASK = LIMIT - 1
TEMP0, TEMP1 = 0x240000, 0x241000


def intervals():
    # For base>=2, every raw fitting positive power has exponent <=63.
    # A square or product of two fitting powers thus tests an exponent <=126.
    cuts = {2, LIMIT}
    for k in range(2, 127):
        low, high = 1, LIMIT
        while low + 1 < high:
            mid = (low + high) // 2
            if mid**k < LIMIT:
                low = mid
            else:
                high = mid
        cuts.add(high)
    points = sorted(cuts)
    require(points[0] == 2 and points[-1] == LIMIT, "incomplete input partition")
    return list(zip(points[:-1], (x - 1 for x in points[1:]), strict=True))


class Word(FreshContext):
    def __init__(self, code, pcs, low, high):
        super().__init__(code, pcs, 1, (0, 0, 0), False, 1, 1)
        self.low, self.high = low, high
        self.descriptor(POWER, 6)
        storewords(self, buf(POWER), [constant(E >> (64 * i)) for i in range(6)])
        self.store(MOD + 20, constant(0, 32))
        self.depth = 0
        self.nscratch = 0
        self.big = {}
        self.count = Counter()
        self.trace = hashlib.sha256()
        self.lifecycle = []
        for i, v in enumerate((OUT, 0, POWER, MOD, CTX, 0)):
            self.set(f"x{i}", v)
        self.put("x1", self.word(1))

    def word(self, k):
        require(
            0 <= k <= 63 and self.high**k < LIMIT,
            "raw accumulator has an overflowing upper endpoint",
        )
        return constant(1) if not k else Value(self.low**k, 64, "wordpow" + str(k))

    def exponent(self, r):
        v = self.read(r)
        if v == constant(1):
            return 0
        require(
            v.symbol is not None and v.symbol.startswith("wordpow"),
            "unlabeled word used as a power",
        )
        e = int(v.symbol[7:])
        require(v == self.word(e), "changed word value")
        return e

    def decoded_op(self, pc, op, body):
        require(self.code[pc] == (op, body), f"changed original word transfer at {pc:#x}")

    def step(self, pc, hook):
        # The upper and lower power at every reached test are exact integers.
        # Monotonicity on [low,high] certifies the same overflow outcome for
        # every base in the interval. The subsequent high register and old
        # flags are killed so no later computation may read their value.
        if pc in (0x3A3A88, 0x3A3B60):
            square = pc == 0x3A3A88
            self.decoded_op(pc, "umulh", "x8, x26, x26" if square else "x8, x24, x26")
            k = self.exponent("x26") + self.exponent("x26" if square else "x24")
            carries = self.low**k >= LIMIT
            require(carries == (self.high**k >= LIMIT), "mixed overflow interval")
            self.reg.pop("x8", None)
            if square:
                self.decoded_op(pc + 4, "cmp", "xzr, x8")
                self.decoded_op(pc + 8, "b.eq", "#0x3a3acc")
                self.flags = {}
                ret = pc + 12 if carries else 0x3A3ACC
            else:
                self.decoded_op(pc + 4, "cbz", "x8, #0x3a3a74")
                ret = pc + 8 if carries else 0x3A3A74
            self.count[
                ("square" if square else "multiply") + ("_spill" if carries else "_fit")
            ] += 1
            return ret
        if pc in (0x3A3ACC, 0x3A3A74):
            square = pc == 0x3A3ACC
            self.decoded_op(pc, "mul", "x26, x26, x26" if square else "x26, x24, x26")
            k = self.exponent("x26") + self.exponent("x26" if square else "x24")
            self.put("x26", self.word(k))
            return pc + 4
        if pc == 0x3A39D8:
            self.decoded_op(pc, "cbz", "x24, #0x3a3a64")
            require(self.exponent("x24") == 1, "wrong original word")
            return pc + 4
        if pc == 0x3A3C6C:
            self.decoded_op(pc, "cmp", "x26, #1")
            self.decoded_op(pc + 4, "b.ne", "#0x3a3c80")
            k = self.exponent("x26")
            self.flags = {}
            return 0x3A3C80 if k else pc + 8
        return super().step(pc, hook)

    def step_event(self, name, k):
        self.trace.update(f"{name}/{k}\n".encode())
        self.count[name] += 1

    def tagged(self, obj, kind):
        require(
            obj in (TEMP0, TEMP1, OUT) and self.big[obj][0] == kind,
            "incorrect stored power or encoding",
        )
        return self.big[obj][1]

    def hook(self, _, pc):
        name = self.names[pc]
        if name in (
            "BN_get_flags",
            "BN_num_bits",
            "BN_num_bits_word",
            "BN_is_odd",
            "BN_is_bit_set",
        ):
            if name == "BN_is_bit_set":
                e, i = self.args(2)
                require(e == POWER, "wrong bit source")
                self.bitchecks.append(i)
            return False
        result = 1
        if name == "BN_CTX_start":
            require(self.args(1) == [CTX] and self.depth == 0, "bad scratch scope")
            self.depth = 1
        elif name == "BN_CTX_get":
            require(
                self.args(1) == [CTX] and self.depth == 1 and self.nscratch < 2, "bad pool object"
            )
            result = (TEMP0, TEMP1)[self.nscratch]
            self.nscratch += 1
        elif name == "BN_MONT_CTX_new":
            require(not self.lifecycle, "duplicate fresh context")
            self.lifecycle.append(name)
            result = MONT
        elif name == "BN_MONT_CTX_set":
            require(
                self.args(3) == [MONT, MOD, CTX] and self.lifecycle == ["BN_MONT_CTX_new"],
                "wrong fresh context",
            )
            self.context_ready = True
            self.context()
            self.lifecycle.append(name)
        elif name == "BN_MONT_CTX_free":
            require(
                self.args(1) == [MONT] and self.lifecycle[-1] == "BN_MONT_CTX_set",
                "wrong released context",
            )
            self.context_ready = False
            self.lifecycle.append(name)
        elif name == "BN_CTX_end":
            require(self.args(1) == [CTX] and self.depth == 1, "bad context teardown")
            self.depth = 0
        elif name == "BN_set_word":
            d = self.addr(self.read("x0"))
            k = self.exponent("x1")
            require(d in (TEMP0, TEMP1, OUT), "other destination")
            self.big[d] = ("ordinary", k)
            self.step_event("set", k)
        elif name == "BN_to_montgomery":
            d, a, mc, ctx = self.args(4)
            require(d == a and (mc, ctx) == (MONT, CTX), "wrong word encoding")
            k = self.tagged(a, "ordinary")
            self.big[d] = ("encoded", k)
            self.step_event("encode", k)
        elif name == "BN_mul_word":
            d = self.addr(self.read("x0"))
            k = self.exponent("x1")
            z = self.tagged(d, "encoded") + k
            self.big[d] = ("widened", z)
            self.step_event("word_product", z)
        elif name == "BN_div":
            quotient, remainder, wide, mod, ctx = self.args(5)
            require(
                (quotient, mod, ctx) == (0, MOD, CTX) and {remainder, wide} == {TEMP0, TEMP1},
                "wrong spill remainder call",
            )
            z = self.tagged(wide, "widened")
            self.big[remainder] = ("encoded", z)
            self.step_event("reduce", z)
        elif name == "BN_mod_mul_montgomery":
            d, a, b, mc, ctx = self.args(5)
            require(d == a == b and (mc, ctx) == (MONT, CTX), "wrong Montgomery square")
            z = self.tagged(a, "encoded") + self.tagged(b, "encoded")
            self.big[d] = ("encoded", z)
            self.step_event("square", z)
        elif name == "BN_from_montgomery":
            d, a, mc, ctx = self.args(4)
            require(d == OUT and (mc, ctx) == (MONT, CTX), "wrong final decoding")
            z = self.tagged(a, "encoded")
            self.big[d] = ("ordinary", z)
            self.step_event("decode", z)
        else:
            raise ValueError("unexpected word-power call " + name)
        callee(self, constant(result))
        return True

    def result(self):
        pc = self.pcs["BN_mod_exp_mont_word"]
        while pc != EXIT:
            self.steps += 1
            require(self.steps < 55000, "unbounded word path")
            try:
                pc = self.step(pc, self.hook)
            except (KeyError, ValueError, AssertionError) as exc:
                raise ValueError(f"{pc:#x}: {exc}") from exc
        abi(self)
        require(
            self.depth == 0
            and self.nscratch == 2
            and self.lifecycle == ["BN_MONT_CTX_new", "BN_MONT_CTX_set", "BN_MONT_CTX_free"]
            and self.read("w0") == constant(1, 32),
            "incomplete word result",
        )
        require(
            self.bitchecks == list(range(E.bit_length() - 2, -1, -1)),
            "wrong actual exponent bit enumeration",
        )
        require(self.tagged(OUT, "ordinary") == E, "incorrect native word exponent")
        require(not self.guards, "unproved symbolic path in word case")
        return dict(
            low=self.low,
            high=self.high,
            counts=dict(sorted(self.count.items())),
            bits=len(self.bitchecks),
            product_trace_sha256=self.trace.hexdigest(),
        )


def run(path):
    from sliding import linked

    _, code, pcs = linked(path)
    rows = [Word(code, pcs, low, high).result() for low, high in intervals()]
    require(rows[0]["low"] == 2 and rows[-1]["high"] == MASK, "missing word endpoints")
    require(
        all(a["high"] + 1 == b["low"] for a, b in zip(rows, rows[1:])), "gap between word intervals"
    )
    return rows


if __name__ == "__main__":
    from pathlib import Path
    import sys

    print(json.dumps(run(Path(sys.argv[1])), sort_keys=True))
