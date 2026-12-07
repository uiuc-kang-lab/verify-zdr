"""Verify the successful protocol::request cleanup on the revised ARM64 client."""
import argparse
from dataclasses import dataclass
from importlib.metadata import version
import json
from pathlib import Path
import sys

ROOT = Path.cwd()
sys.path[:0] = [str(ROOT / "proof/v2-arm64"), str(ROOT / "proof/model-decoder")]
import request_handoff as identity
from client_application_verdict import Response, bytes_le

PARENT = "018412fdc518840388b1a8c7daf456e9ba401b9bffb7da0993f5cf5295cf3e9b"
FREE = 0x561030
SAVED = (29, 30, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19)


@dataclass(frozen=True)
class Wipe:
    name: str
    head: int
    branch: int
    base_reg: str
    remaining_reg: str | None

    @property
    def exit(self):
        return self.branch + 4


LOOPS = (
    Wipe("response_length", 0x38a244, 0x38a250, "x24", "x26"),
    Wipe("response_capacity", 0x38a260, 0x38a270, "x24", None),
    Wipe("request_length", 0x38a2ac, 0x38a2b8, "x19", "x21"),
    Wipe("request_capacity", 0x38a2c8, 0x38a2d8, "x19", None),
)


def inside(s, address, start, size):
    return s.a.land([s.a.bvuge(address, start), s.a.bvult(address, start + size)])


def disjoint(s, a, n, b, m):
    return s.a.lor([s.a.equal(n, s.bv(0)), s.a.equal(m, s.bv(0)),
                    s.a.bvule(a + n, b), s.a.bvule(b + m, a)])


def native_iteration(s, loop, base, length, index):
    """Execute one entire loop body. Check the full memory and register footprint."""
    target = base + index
    allowed = {"pc", "n", "z", "c", "v", "x8", loop.remaining_reg or "x9"}
    stores = []
    for pc in range(loop.head, loop.branch + 4, 4):
        s.add("loop instruction PC", s.word("pc"), pc)
        inst = s.ins()
        written = {s.t.getParentRegister(r).getName() for r, _ in inst.getWrittenRegisters()}
        identity.require(written <= allowed and not inst.getLoadAccess(), "changed loop footprint")
        stores.extend(inst.getStoreAccess())
    identity.require(len(stores) == 1 and stores[0][0].getSize() == 1, "changed store width or count")
    memory, value = stores[0]
    s.add("actual store address", memory.getLeaAst(), target)
    s.add("actual stored byte", value, 0)
    nxt = index + s.bv(1)
    if loop.remaining_reg:
        s.add("next remaining", s.word(loop.remaining_reg), length - nxt)
        s.add("next pointer", s.word("x8"), base + nxt)
    else:
        s.add("next offset", s.word("x8"), nxt)
        s.add("previous offset", s.word("x9"), index)
    s.add("next PC including last iteration", s.word("pc"),
          s.a.ite(s.a.equal(nxt, length), s.bv(loop.exit), s.bv(loop.head)))


def iteration(image, loop):
    s = Response(image)
    base = s.symbol("workspace", 0x71200000)
    cap = s.symbol("owned_extent", 100)
    n = s.symbol("wipe_count", 63)
    i = s.symbol("bytes_already_zeroed", 17)
    protected = s.symbol("any_byte_to_preserve", 0x72314200)
    z, one = s.bv(0), s.bv(1)
    a = s.a
    s.domain.extend([a.bvuge(base + cap, base), a.bvule(n, cap), a.bvult(i, n),
                     a.lnot(inside(s, protected, base, cap))])
    s.put(**{loop.base_reg: base})
    if loop.remaining_reg:
        s.put(**{loop.remaining_reg: n-i, "x8": base+i})
    else:
        s.put(x1=n, x8=i)
    s.start(loop.head)
    native_iteration(s, loop, base, n, i)
    following = i + one
    s.claims.extend([
        ("exact store in owned extent", inside(s, base+i, base, cap)),
        ("all disjoint bytes preserved", a.distinct(base+i, protected)),
        ("strictly increasing prefix", a.bvugt(following, i)),
        ("next prefix in bounds", a.bvule(following, n)),
        ("positive natural rank", a.bvugt(n-i, z)),
        ("strictly decreasing natural rank", a.bvult(n-following, n-i)),
        ("stop iff rank zero", a.equal(a.equal(s.word("pc"), s.bv(loop.exit)), a.equal(n-following, z))),
    ])
    return s.result()


def allocation_setup(image):
    """Trace all four successful temporary allocations up to the request-effects call."""
    s = Response(image, stack_bytes=0x900, sp_offset=0x200)
    body = s.symbol("accepted_request_length", 22)
    req_bound = s.symbol("session_request_maximum", 400, 32)
    resp_bound = s.symbol("session_response_maximum", 555, 32)
    s.domain.append(s.a.bvule(body, s.a.zx(32, req_bound)))
    s.write(s.sp + s.bv(0x150), bytes_le(s, req_bound, 4) + bytes_le(s, resp_bound, 4))
    s.put(x27=body)
    s.start(0x38a038)
    def secret(name, size, desc, ret, sample):
        s.until(0x512df4)
        s.args(name + " SecretBuffer::new size", size)
        s.add(name + " descriptor slot", s.word("x8"), desc)
        ptr = s.symbol(name + "_owned_backing", sample)
        cap = s.symbol(name + "_owned_capacity", 777)
        s.domain.extend([s.a.bvuge(cap, size), s.a.bvugt(ptr + cap, ptr)])
        s.ordinary("successful disjoint SecretBuffer::new " + name, ret)
        s.words(desc, cap, ptr, size)
        return ptr, cap
    def wire(name, size, ret, sample):
        s.until(0x38b0d0)
        s.args(name + " zeroed allocation size and alignment", size, 1)
        ptr = s.symbol(name + "_owned_backing", sample)
        s.domain.extend([s.a.distinct(ptr, s.bv(0)), s.a.bvugt(ptr+size, ptr)])
        s.ordinary("successful disjoint zeroed allocation " + name, ret)
        s.put(x0=ptr)
        return ptr
    req_len = body + s.bv(9)
    resp_len = s.a.zx(32, resp_bound) + s.bv(10)
    req, req_cap = secret("request_record", req_len, s.sp+s.bv(0x158), 0x38a070, 0x71000000)
    ciphertext = wire("request_wire", body+s.bv(25), 0x38a084, 0x72000000)
    incoming = wire("response_wire", s.bv(0xf01a), 0x38a09c, 0x73000000)
    resp, resp_cap = secret("response_plaintext", resp_len, s.sp+s.bv(0x170), 0x38a0b0, 0x74000000)
    s.until(0x56c310)
    s.args("disjoint Established copy extent", s.sp + s.bv(0x190), None, 0x130)
    s.ordinary("copy Established to the request-effects argument", 0x38a0c4)
    s.until(0x383ef8)
    for name, value in {"x19": req, "x21": req_len, "x22": ciphertext, "x20": body+s.bv(25),
                        "x23": incoming, "x24": resp, "x26": resp_len}.items():
        s.add("live cleanup owner in " + name, s.word(name), value)
    s.args("record and encrypted request passed to effects", None,None,None,None,None,req,req_len,ciphertext)
    for offset, value in ((0,body+s.bv(25)), (8,incoming), (16,s.bv(0xf01a)), (24,resp),
                          (32,resp_len), (0x158,req_cap), (0x170,resp_cap)):
        s.bytes_at("stored effects argument or retained capacity", s.sp+s.bv(offset), bytes_le(s,value,8))
    return s.result()


def protected_geometry(image):
    """Arbitrary byte of either returned object or live frame is outside every scratch footprint."""
    s = Response(image)
    a = s.a
    p = s.symbol("scratch_allocation", 0x71000000)
    extent = s.symbol("allocation_size", 145)
    fresh = s.symbol("returned_allocation", 0x76000000)
    cap = s.symbol("returned_capacity", 99)
    slot = s.symbol("result_descriptor", 0x79000000)
    probe = s.symbol("any_protected_byte", 0x76000003)
    frame = s.sp
    protected = [(slot, s.bv(32)), (fresh, cap), (frame, s.bv(0x340))]
    s.domain.extend(a.bvuge(base + n, base) for base, n in [(p, extent), *protected])
    s.domain.extend(disjoint(s, p, extent, base, n) for base, n in protected)
    s.domain.append(a.lor([inside(s, probe, base, n) for base, n in protected]))
    s.claims.append(("no byte of the caller result, fresh allocation or active frame can be freed or wiped",
                     a.lnot(inside(s, probe, p, extent))))
    return s.result()


def summarize(s, loop, base, n):
    """Apply the checked induction at its actual entry and execute its last iteration.

    No intervening observation reads either wipe's scratch bytes. All stores of
    omitted iterations belong to the one owned range, proved in iteration().
    """
    s.add("actual loop entry", s.word("pc"), loop.head)
    s.add("entry base", s.word(loop.base_reg), base)
    if loop.remaining_reg:
        s.add("entry pointer", s.word("x8"), base)
        s.add("entry remaining", s.word(loop.remaining_reg), n)
    else:
        s.add("entry offset", s.word("x8"), 0)
        s.add("entry capacity", s.word("x1"), n)
    s.claims.append(("nonempty summarized range", s.a.bvugt(n, s.bv(0))))
    last = n - s.bv(1)
    if loop.remaining_reg:
        s.put(**{loop.remaining_reg: 1, "x8": base+last})
    else:
        s.put(x8=last)
    # The final body overwrites condition flags before its branch. Indexed loops
    # also overwrite x9 before reading it. The other registers are invariant.
    native_iteration(s, loop, base, n, last)
    s.add("final iteration reaches exit", s.word("pc"), loop.exit)


def traverse(image, response_case, request_case):
    s = Response(image, stack_bytes=0x900, sp_offset=0x200)
    preserved_simd = {k: s.word(f"d{k}") for k in range(8, 16)}
    saved = {f"x{k}": s.symbol(f"callers_x{k}", 0x987000+k) for k in SAVED}
    s.put(**saved, sp=s.sp + s.bv(0x340))
    s.start(0x389ff4)
    s.until(0x38a020)
    s.add("protocol stack at constructor", s.word("sp"), s.sp)
    s.add("protocol frame pointer", s.word("x29"), s.sp + s.bv(0x2e0))
    # At response_output::materialize's successful cut. Only the private scratch
    # descriptors, the caller's saved frame and the allocation contract are used.
    s.native_stores.clear()
    def owner(name, mode, address):
        p = s.symbol(name + "_base", address)
        n = s.symbol(name + "_length", 28 if mode == "live" else 0)
        cap = s.symbol(name + "_capacity", 0 if mode == "empty" else 64)
        z = s.bv(0)
        s.domain.extend([s.a.bvule(n, cap), s.a.bvuge(p + cap, p),
                         (s.a.distinct if mode == "live" else s.a.equal)(n, z),
                         (s.a.equal if mode == "empty" else s.a.distinct)(cap, z)])
        return p, n, cap
    resp, rn, rc = owner("response", response_case, 0x71000000)
    req, qn, qc = owner("request", request_case, 0x72000000)
    wire_resp = s.symbol("response_wire_allocation", 0x73000000)
    wire_req = s.symbol("request_wire_allocation", 0x74000000)
    wire_n = s.symbol("request_wire_allocation_size", 55)
    s.domain.extend([s.a.bvugt(wire_n, s.bv(0)), s.a.bvuge(wire_req + wire_n, wire_req),
                     s.a.bvuge(wire_resp + s.bv(0xf01a), wire_resp)])
    # This arbitrary address can be any protected byte from protected_geometry.
    # Each occupied scratch range excludes it at ownership transfer. Empty
    # allocations impose no constraint on their (possibly dangling) pointer.
    probe = s.symbol("arbitrary_byte_of_protected_object", 0x75800009)
    living = [(resp, rc), (req, qc), (wire_req, wire_n), (wire_resp, s.bv(0xf01a))]
    for base, size in living:
        s.domain.append(s.a.lnot(inside(s, probe, base, size)))
        s.domain.append(disjoint(s, base, size, s.sp, s.bv(0x340)))
    s.words(s.sp + s.bv(0x170), rc)
    s.words(s.sp + s.bv(0x158), qc)
    s.put(x19=req, x20=wire_n, x21=qn, x22=wire_req, x23=wire_resp, x24=resp, x26=rn)
    s.start(0x38a1c8)
    frees = []
    def to(pc):
        s.until(pc, limit=32)
        identity.require(not s.native_stores, "unexpected store outside the verified loops")
    def wipe(loop, base, n, active, bypass):
        if active:
            to(loop.head)
            extent = rc if loop.base_reg == "x24" else qc
            s.claims.extend([("actual loop fits protected allocation", s.a.bvule(n, extent)),
                             ("actual loop owner excludes protected byte", s.a.lnot(inside(s, probe, base, extent)))])
            summarize(s, loop, base, n)
        else:
            # Stop on the actual bypass before fast-forwarding any loop.
            actual = s.until(loop.head, bypass, limit=8)
            identity.require(actual == bypass and not s.native_stores, "empty range entered wipe")
    def free(label, base, size, ret):
        to(0x38b0c8)
        s.args("deallocate only " + label, base, size, 1)
        s.claims.append(("actual deallocation arguments preserve protected byte",
                         s.a.lnot(inside(s, probe, s.word("x0"), s.word("x1")))))
        for pc in (0x5332b4, 0x560a94, FREE):
            to(pc)
        s.add("ordinary deallocator stack", s.word("sp"), s.sp)
        # The inherited generic call helper havocs all SIMD registers. AAPCS64
        # preserves the low 64 bits of v8..v15 across an ordinary free.
        low = {k: s.word(f"d{k}") for k in range(8, 16)}
        s.ordinary("ordinary musl free of " + label, ret)
        for k, d in low.items():
            hi = s.a.extract(127, 64, s.word(f"q{k}"))
            s.put(**{f"q{k}": s.a.concat([hi, d])})
        frees.append(label)
    wipe(LOOPS[0], resp, rn, response_case == "live", 0x38a254)
    wipe(LOOPS[1], resp, rc, response_case != "empty", 0x38a284)
    if response_case != "empty":
        free("response workspace", resp, rc, 0x38a280)
    free("response wire", wire_resp, s.bv(0xf01a), 0x38a294)
    free("request wire", wire_req, wire_n, 0x38a2a4)
    wipe(LOOPS[2], req, qn, request_case == "live", 0x38a2bc)
    wipe(LOOPS[3], req, qc, request_case != "empty", 0x38a2ec)
    if request_case != "empty":
        free("request workspace", req, qc, 0x38a2e8)
    to(0x38a308)
    inst = s.ins()
    identity.require(not inst.getLoadAccess() and not inst.getStoreAccess(), "unexpected return access")
    s.add("original caller return address", s.word("pc"), saved["x30"])
    s.add("restored original stack", s.word("sp"), s.sp + s.bv(0x340))
    for name, value in saved.items():
        s.add("restored " + name, s.word(name), value)
    for k, value in preserved_simd.items():
        s.add("unchanged low SIMD register " + str(k), s.word(f"d{k}"), value)
    return s.result() | {"ordinary_frees_in_order": frees}


def run(path):
    image = path.read_bytes()
    identity.require(identity.sha(image) == identity.REVISED, "different client")
    directory = ROOT / "proof/v2-arm64"
    record = (directory / "response-output.json").read_bytes()
    identity.require(identity.sha(record) == PARENT, "different response constructor proof")
    parent = json.loads(record)
    identity.require(identity.sha((directory / "response_output.py").read_bytes()) == parent["checker_sha256"],
                     "different parent checker")
    writers_path = ROOT / identity.WRITERS
    identity.require(identity.sha(writers_path.read_bytes()) == identity.PINS[identity.WRITERS],
                     "different stock verifier locator")
    writers = identity.load(writers_path, "receipt_writers")
    prior = writers.PRIOR.read_bytes()
    identity.require(identity.sha(prior) == parent["stock_verifier_sha256"], "different execution engine receipt")
    for name, expected in json.loads(prior)["source_inputs_sha256"].items():
        identity.require(identity.sha((ROOT / name).read_bytes()) == expected, "different engine source " + name)
    identity.require(version("triton-library") == parent["triton"], "different Triton")
    loops = {loop.name: iteration(image, loop) for loop in LOOPS}
    modes = ("empty", "reserved", "live")
    paths = {r + "/" + q: traverse(image, r, q) for r in modes for q in modes}
    setup = allocation_setup(image)
    geometry = protected_geometry(image)
    for case in [*loops.values(), *paths.values(), setup, geometry]:
        identity.require(case["obligations"] > 0 and set(case["unsat_batches"]) == {"Z3", "Bitwuzla"}
                         and min(case["unsat_batches"].values()) > 0, "missing dual-solver proof")
    return {"schema": "arm64-protocol-request-success-cleanup/v1",
            "client_sha256": identity.REVISED, "checker_sha256": identity.sha(Path(__file__).read_bytes()),
            "response_output_sha256": PARENT, "triton": parent["triton"], "loops": loops,
            "allocation_setup": setup, "protected_byte": geometry, "control_paths_response_request": paths,
            "scope": {"entry": "0x38a1c8 after the successful Response constructor store",
                      "return": "0x38a308 RET through the original caller link register",
                      "owners": "well-formed scratch allocations at entry, correct saved frame, nonwrapping ranges, each length <= capacity",
                      "separation": "each freed allocation is owned, live and disjoint from the other live owners, the active stack frame, caller result slot (32 bytes) and fresh returned allocation",
                      "callee": "ordinary returning AAPCS64 musl __libc_free respects other live objects and the caller frame",
                      "mode": "empty means zero length and capacity; reserved means zero length and positive capacity; live means positive length and capacity"}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("revised", type=Path)
    print(json.dumps(run(parser.parse_args().revised), sort_keys=True, indent=2))
