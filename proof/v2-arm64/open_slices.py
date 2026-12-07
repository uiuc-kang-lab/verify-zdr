"""Check the instruction and data access paths used by two stock ARM64 open theorems."""
import argparse
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path.cwd()
DECODER = ROOT / "proof/model-decoder"
sys.path[:0] = [str(ROOT / "proof/v2-arm64"), str(DECODER)]
import request_seal as seal
from client_response_open import Transport

OPEN = "ca67ce14c0ef058c086db2e25ad57742c716a0da8a1bb2131abb8d52c4a87828"
KEY = "CLIENT_SNOW_DECRYPT_KEY_DERIVATION"
TAG = "CLIENT_AEAD_VERIFY_AND_ROUTE"
DECRYPT, DETACHED, STREAM = 0x514534, 0x516d58, 0x51736c


def require(test, description):
    if not test:
        raise ValueError(description)


def hash_bytes(data):
    return hashlib.sha256(data).hexdigest()


class PathProof(Transport):
    """Pair every instruction fetch and ELF data read with the other actual image."""

    def __init__(self, image, counterpart, extent, offset, writable):
        super().__init__(image, stack_bytes=extent, sp_offset=offset)
        self.other = counterpart
        self.bounds = writable
        self.accesses = []
        self.static_data = {}

    def ins(self):
        pc = self.word("pc").evaluate()
        require(self.static(pc, 4, 5) == seal.section(self.other, pc, 4, 1),
                f"different reached instruction at {pc:#x}")
        return super().ins()

    def access(self, m, write):
        absolute, width = m.getAddress(), m.getSize()
        region = self.locate(absolute, width)
        if region is None:
            require(not write, "non-private store")
            data = self.static(absolute, width, 4)
            require(data == seal.section(self.other, absolute, width, 4), "different reached ELF data")
            key = (absolute, width)
            self.static_data[key] = data.hex()
            field, offset = "read-only ELF", absolute
        else:
            field, offset = region.name, absolute - region.witness
            if write:
                lo, hi = self.bounds
                require(field == "caller_stack" and lo <= offset <= hi - width,
                        "store outside theorem's memory frame")
        # The inherited checker proves this numeric representative equals the
        # symbolic effective address for each load/store on every admitted run.
        self.accesses.append((self.steps[-1], field, offset, width, bool(write)))
        super().access(m, write)

    def bank(self, registers):
        return {reg:self.word(reg) for reg in registers}

    def finish(self, bank):
        for reg, expected in bank.items():
            self.add("preserved " + reg, self.word(reg), expected)
        result = self.result()
        counts = Counter((name, write) for _, name, _, _, write in self.accesses)
        result["accesses"] = {f"{name}/{'write' if write else 'read'}":n
                              for (name, write), n in sorted(counts.items())}
        result["access_trace_sha256"] = hash_bytes(json.dumps(self.accesses,separators=(",",":")).encode())
        result["read_only_elf"] = {f"{p:#x}+{n}":data for (p,n),data in sorted(self.static_data.items())}
        result["unique_instructions"] = len(set(self.steps))
        return result


def key_schedule(image, other):
    # The stock theorem permits [SP-272,SP+512) as its write frame. The client
    # actually uses separate private receive-key storage for its 32-byte input.
    state = PathProof(image, other, 784, 272, (0,784))
    key = state.place("receive_key", 32)
    original = state.arbitrary("T2_byte_", 32)
    state.write(key, original)
    state.write(state.sp + state.bv(449), state.arbitrary("stream_padding_", 3))
    nonce = state.symbol("nonce", 0)
    state.put(x25=key, x26=nonce, x27=state.sp + state.bv(132),
              x28=state.sp + state.bv(320), x29=state.sp + state.bv(512))
    fixed = state.bank(["sp", *(f"x{i}" for i in range(19,30)), *(f"q{i}" for i in range(4,32))])
    state.start(DECRYPT + 104)
    state.until(DECRYPT + 564, limit=12000)
    state.bytes_at("read-only receive key", key, original)
    return state.finish(fixed)


def verify_tag(image, other, equal):
    state = PathProof(image, other, 16, 16, (12,13))
    actual = state.place("computed_tag", 16)
    supplied = state.place("supplied_tag", 16)
    a = state.arbitrary("computed_", 16)
    b = state.arbitrary("supplied_", 16)
    if not equal:
        state.t.setConcreteVariableValue(b[7].getSymbolicVariable(), b[7].evaluate() ^ 1)
    same = state.a.land([state.a.equal(x,y) for x,y in zip(a,b,strict=True)])
    state.domain.append(same if equal else state.a.lnot(same))
    state.write(actual, a)
    state.write(supplied, b)
    ctx, dst, length = [state.symbol(label, v) for label,v in
                        (("context",0x61000000),("destination",0x62000000),("length",41))]
    state.put(x29=actual + state.bv(16), x22=supplied, x19=ctx, x21=dst, x20=length)
    # Registers outside the theorem's MAYCHANGE list must survive.
    modified = {0,1,2,8,9,10,22,23,24,30}
    bank = state.bank(["sp", *(f"x{i}" for i in range(31) if i not in modified), *(f"q{i}" for i in range(32))])
    state.start(DETACHED + 420)
    state.until(STREAM, DETACHED + 856, limit=700)
    state.add("tag-directed exit", state.word("pc"), STREAM if equal else DETACHED + 856)
    state.add("tag-directed status", state.word("x22"), int(not equal))
    if equal:
        state.add("authorized stream returns to the selected continuation",state.word("x30"), DETACHED + 856)
        state.args("selected in-place payload stream", ctx + state.bv(56), dst, length)
    state.bytes_at("computed tag preserved", actual, a)
    state.bytes_at("supplied tag preserved", supplied, b)
    return state.finish(bank)


def check(stock, revised):
    images = [p.read_bytes() for p in (stock,revised)]
    require([hash_bytes(data) for data in images] == [seal.STOCK, seal.REVISED], "different selected images")
    receipt = seal.archived(DECODER / "client_response_open_evidence.json", OPEN)
    for path, expected in receipt["input_sha256"].items():
        require(hash_bytes((ROOT / path).read_bytes()) == expected, "different input " + path)
    parent_log = gzip.decompress((DECODER / "client-open-kernel.log.gz").read_bytes()).decode()
    terms = {}
    for name in (KEY,TAG):
        term = parent_log.split("BEGIN " + name + "\n")[1].split("\nEND " + name + "\n")[0]
        require(hash_bytes(term.encode()) == receipt["hol_statement_sha256"][name], "different HOL theorem")
        terms[name] = hash_bytes(term.encode())
    checks = {}
    for name, fn, args in ((KEY,key_schedule,()), (TAG+"/equal",verify_tag,(True,)), (TAG+"/different",verify_tag,(False,))):
        old = fn(images[0], images[1], *args)
        new = fn(images[1], images[0], *args)
        require(old == new, "different reached execution or effective-address obligations in " + name)
        checks[name] = new
    return {
        "schema":"revised-response-open-theorem-slices-v1","checker_sha256":hash_bytes(Path(__file__).read_bytes()),
        "stock_client_sha256":seal.STOCK, "revised_client_sha256":seal.REVISED, "stock_open_sha256":OPEN,
        "stock_kernel_statements_sha256":terms, "identical_checked_slices":checks,
        "domain":"At the linked application PCs, separate live stack and input regions outside either code image, arbitrary receive key and nonce, arbitrary tag values under equality or inequality.",
        "kernel_boundary":"Stock kernel statements require their full original byte lists. The paired application slices use the same instructions and immutable data, preserve the named register/stack frame and discharge both tag exits. An unconditional kernel derivation of the two statements for revised byte-list constants remains open.",
    }


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock",type=Path)
    parser.add_argument("revised",type=Path)
    print(json.dumps(check(**vars(parser.parse_args())),indent=2,sort_keys=True))
