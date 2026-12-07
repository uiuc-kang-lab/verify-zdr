#!/usr/bin/env python3
"""Prove the stock ARM64 client checks the exact first Nitro CA before profile parsing."""

import argparse
import hashlib
import inspect
import json
from pathlib import Path
import struct
import sys

sys.dont_write_bytecode = True
CLIENT = "4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38"
ANCHOR_HASH = "641a0321a3e244efe456463195d606317ed7cdcc3c1756e09893f3c68f79bb5b"
ANCHOR = 0x22DF13
SIZE = 533
CALL = 0x383080
ENTRY = 0x389894
HEAD = 0x3898F0
NEXT = 0x389908
REJECT = 0x389954
PROFILE = 0x5239EC
RETURN = 0x3830AC
APP_REJECT = 0x383440
FRAME = 0x6A0
FLAGS = {"n", "z", "c", "v"}
SAVED = (29, 30, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def cell(s, address, size):
    return s.t.getMemoryAst(MemoryAccess(address.evaluate(), size))


def region(s, name, witness, size):
    return s.region(name, witness, size).pointer


def offset(s, base, n):
    return base + s.bv(n)


def put(s, base, offset_bytes, value):
    s.mem(offset(s, base, offset_bytes).evaluate(), value)


def instr(s, pc, regs=(), reads=(), writes=()):
    ins = s.step(pc, set(regs))
    for actual, expected in ((ins.getLoadAccess(), reads), (ins.getStoreAccess(), writes)):
        require(len(actual) == len(expected), f"memory footprint at {pc:#x}")
        for (access, _), (address, width) in zip(actual, expected):
            require(access.getSize() == width, f"memory width at {pc:#x}")
            s.add("effective address", access.getLeaAst(), address)


def finish(s):
    s.discharged()
    return {"instructions": len(s.steps), "symbolic_claims": len(s.claims)}


def caller(raw):
    s = Slice(raw, CALL)
    frame = region(s, "approval_frame", 0x55000000, 0x1000)
    s.domain.append(s.a.equal(frame & s.bv(15), s.bv(0)))
    s.reg(s.r.sp, frame)
    provider = s.symbol("provider", 0x55663300)
    leaf = s.symbol("leaf", 0x55773300)
    length = s.symbol("leaf_length", 576)
    clock = s.word("x25")
    for pos, sym in ((0x28, provider), (0x9F8, leaf), (0xA00, length)):
        put(s, frame, pos, sym)
    loads = {0x383080: (0x28, "x9"), 0x383084: (0x9F8, "x3"),
             0x383090: (0xA00, "x4")}
    regs = ["x9", "x3", "x1", "x1", "x4", "x8", "x0", "x5", "x2", "x6", "x30"]
    for pc, reg in zip(range(CALL, RETURN, 4), regs, strict=True):
        reads = [(offset(s, frame, loads[pc][0]), 8)] if pc in loads else []
        instr(s, pc, [reg], reads=reads)
    for reg, value in (("x0", offset(s, provider, 16)), ("x1", ANCHOR), ("x2", SIZE),
                       ("x3", leaf), ("x4", length), ("x5", offset(s, frame, 0x9E0)),
                       ("x6", clock), ("x8", offset(s, frame, 0xB80)), ("x30", RETURN),
                       ("pc", ENTRY), ("sp", frame)):
        s.add("selected PKI call " + reg, s.word(reg), value)
    return finish(s)


def prologue(raw, arm):
    s = Slice(raw, ENTRY)
    frame = region(s, "PKI_frame", 0x55000000, FRAME)
    out = region(s, "return_area", 0x56000000, 16)
    chain = region(s, "chain_vec", 0x57000000, 24)
    entries = region(s, "chain_descriptor_array", 0x58000000, 16 * 16)
    sp = offset(s, frame, FRAME)
    s.domain.append(s.a.equal(sp & s.bv(15), s.bv(0)))
    s.reg(s.r.sp, sp)
    s.reg(s.r.x1, s.bv(ANCHOR))
    s.reg(s.r.x2, s.bv(SIZE))
    s.reg(s.r.x5, chain)
    s.reg(s.r.x8, out)
    originals = {n: s.word(f"x{n}") for n in SAVED}
    count = s.symbol("certificate_count", {"empty": 0, "too_many": 17}.get(arm, 1))
    length = s.symbol("first_root_length", 532 if arm == "length_mismatch" else SIZE)
    base = s.symbol("first_root_pointer", 0x59000000)
    put(s, chain, 8, entries)
    put(s, chain, 16, count)
    put(s, entries, 0, base)
    put(s, entries, 8, length)
    if arm == "empty":
        s.domain.append(s.a.equal(count, s.bv(0)))
    elif arm == "too_many":
        s.domain.append(s.a.bvugt(count, s.bv(16)))
    else:
        s.domain.extend([s.a.bvuge(count, s.bv(1)), s.a.bvule(count, s.bv(16))])
        eq = s.a.equal(length, s.bv(SIZE))
        s.domain.append(s.a.lnot(eq) if arm == "length_mismatch" else eq)
    for k in range(6):
        instr(s, ENTRY + 4*k, ["sp"], writes=[(offset(s, frame, 0x640 + 16*k), 16)])
    instr(s, 0x3898AC, ["x29"])
    instr(s, 0x3898B0, ["sp"])
    instr(s, 0x3898B4, ["xzr"], reads=[(frame, 8)])
    instr(s, 0x3898B8, ["x19"], reads=[(offset(s, chain, 16), 8)])
    instr(s, 0x3898BC)
    if arm != "empty":
        instr(s, 0x3898C0, FLAGS)
        instr(s, 0x3898C4)
    if arm not in ("empty", "too_many"):
        instr(s, 0x3898D8, ["x24"], reads=[(offset(s, chain, 8), 8)])
        instr(s, 0x3898DC, ["x9"], reads=[(offset(s, entries, 8), 8)])
        instr(s, 0x3898E0, FLAGS)
        instr(s, 0x3898E4)
        if arm == "compare":
            instr(s, 0x3898E8)
            instr(s, 0x3898EC, ["x9"], reads=[(entries, 8)])
            s.add("first root source pointer", s.word("x9"), base)
            s.add("first descriptor retained", s.word("x24"), entries)
            s.add("pinned root pointer", s.word("x1"), ANCHOR)
            s.add("positive remaining root length", s.word("x2"), SIZE)
    target = {"empty": 0x3898D0, "too_many": 0x3898C8,
              "length_mismatch": REJECT, "compare": HEAD}[arm]
    s.add("guard successor", s.word("pc"), target)
    s.add("intact result address", s.word("x8"), out)
    s.add("allocated frame base", s.word("sp"), frame)
    for j, n in enumerate(SAVED):
        s.add("saved original register", cell(s, offset(s, frame, 0x640+8*j), 8), originals[n])
    return finish(s)


def comparison(raw, same):
    s = Slice(raw, HEAD)
    base = region(s, "first_root", 0x59000000, SIZE)
    i = s.symbol("compared_prefix_length", 37)
    s.domain.append(s.a.bvult(i, s.bv(SIZE)))
    actual = base + i
    expected = s.bv(ANCHOR) + i
    # The local lemma allows an arbitrary octet on either side. Specialization
    # to the ELF .rodata follows from the proved effective address at every i.
    b = s.symbol("presented_octet", 81, 8)
    c = s.symbol("anchor_octet", 81 if same else 117, 8)
    eq = s.a.equal(b, c)
    s.domain.append(eq if same else s.a.lnot(eq))
    s.mem(actual.evaluate(), b)
    s.mem(expected.evaluate(), c)
    s.reg(s.r.x9, actual)
    s.reg(s.r.x1, expected)
    s.reg(s.r.x2, s.bv(SIZE) - i)
    instr(s, HEAD, ["x9", "x10"], reads=[(actual, 1)])
    instr(s, HEAD+4, ["x1", "x11"], reads=[(expected, 1)])
    instr(s, HEAD+8, FLAGS)
    instr(s, HEAD+12)
    s.add("loaded presented byte", s.word("x10"), s.a.zx(56, b))
    s.add("loaded anchor byte", s.word("x11"), s.a.zx(56, c))
    s.add("next presented byte", s.word("x9"), offset(s, actual, 1))
    s.add("next anchor byte", s.word("x1"), offset(s, expected, 1))
    if same:
        instr(s, HEAD+16, ["x2"] + list(FLAGS))
        instr(s, HEAD+20)
        rem = s.bv(SIZE)-i-s.bv(1)
        s.add("strictly decreased remaining length", s.word("x2"), rem)
        s.add("exact equal-byte successor", s.word("pc"),
              s.a.ite(s.a.equal(i, s.bv(SIZE-1)), s.bv(NEXT), s.bv(HEAD)))
    else:
        s.add("first difference selects Root rejection", s.word("pc"), REJECT)
    return finish(s)


def exit_path(raw, arm):
    start = {"empty": 0x3898D0, "too_many": 0x3898C8, "root": REJECT}[arm]
    code = {"empty": 0, "too_many": 1, "root": 2}[arm]
    s = Slice(raw, start)
    frame = region(s, "PKI_frame", 0x55000000, FRAME)
    out = region(s, "return_area", 0x56000000, 16)
    s.reg(s.r.sp, frame)
    s.reg(s.r.x8, out)
    s.domain.append(s.a.equal(frame & s.bv(15), s.bv(0)))
    saved = {}
    for j, n in enumerate(SAVED):
        saved[n] = s.symbol(f"original_x{n}", 0x66000004 + n*4)
        put(s, frame, 0x640 + 8*j, saved[n])
    if arm == "empty":
        instr(s, start, writes=[(offset(s, out, 8), 1)])
        instr(s, start+4)
    else:
        instr(s, start, ["x9"])
        if arm == "too_many":
            instr(s, start+4)
        instr(s, 0x389958, writes=[(offset(s, out, 8), 1)])
    instr(s, 0x38995C, writes=[(out, 8)])
    instr(s, 0x389960, ["sp"])
    for j in range(6):
        pos = 0x690 - 16*j
        regs = [f"x{n}" for n in SAVED[10-2*j:12-2*j]]
        instr(s, 0x389964+4*j, regs+["sp"], reads=[(offset(s, frame, pos), 16)])
    instr(s, 0x38997C)
    for n, v in saved.items():
        s.add("restored original general register", s.word(f"x{n}"), v)
    s.add("returned to original link address", s.word("pc"), saved[30])
    s.add("restored SP", s.word("sp"), offset(s, frame, FRAME))
    s.add("rejected null niche", cell(s, out, 8), 0)
    s.add("original Rust rejection code", cell(s, offset(s, out, 8), 1), code)
    return finish(s)


def matched_profile(raw):
    s = Slice(raw, NEXT)
    frame = region(s, "PKI_frame", 0x55000000, FRAME)
    entries = region(s, "chain_descriptor_array", 0x58000000, 16)
    first = s.symbol("original_root_der_pointer", 0x59000000)
    put(s, entries, 0, first)
    put(s, entries, 8, s.bv(SIZE))
    s.reg(s.r.sp, frame)
    s.reg(s.r.x24, entries)
    ops = (((), 0x50, 16), (["x8"], None, 0), (["x28"], None, 0), ((), 0x60, 16),
           (["x8"], None, 0), ((), 0x40, 16), (["x0","x1"], None, 0),
           ((), 0x30, 16), (["x30"], None, 0))
    for j, (regs, pos, size) in enumerate(ops):
        writes = [] if pos is None else [(offset(s, frame, pos), size)]
        reads = [(entries, 16)] if j == 6 else []
        instr(s, NEXT + 4*j, regs, reads, writes)
    s.add("original certificate profile parser entry", s.word("pc"), PROFILE)
    s.add("actual first DER input", s.word("x0"), first)
    s.add("actual first DER length", s.word("x1"), SIZE)
    s.add("profile output address", s.word("x8"), offset(s, frame, 0x440))
    s.add("profile return", s.word("x30"), 0x38992C)
    return finish(s)


def returned_to_caller(raw):
    s = Slice(raw, RETURN)
    frame = region(s, "approval_frame", 0x55000000, 0x1000)
    s.reg(s.r.sp, frame)
    put(s, frame, 0xB80, s.bv(0))
    instr(s, RETURN, ["x8"], reads=[(offset(s, frame, 0xB80), 8)])
    instr(s, RETURN+4, writes=[(offset(s, frame, 8), 8)])
    instr(s, RETURN+8)
    s.add("ordinary approval failure branch", s.word("pc"), APP_REJECT)
    return finish(s)


def fold_533(raw, der):
    # Apply the two universally checked loop transfers in decreasing order of i.
    # Record the first unequal position (533 when every presented octet agrees).
    s = Slice(raw, HEAD)
    s.domain.append(s.a.equal(s.bv(1), s.bv(1)))
    words = [s.symbol(f"presented_{i}", b, 8) for i, b in enumerate(der)]
    equal = [s.a.equal(x, s.bv(b, 8)) for x, b in zip(words, der, strict=True)]
    after = s.bv(SIZE, 16)
    for i in reversed(range(SIZE)):
        after = s.a.ite(equal[i], after, s.bv(i, 16))
    s.claims.append(("advance to the original parser iff entire DER is identical",
                     s.a.iff(s.a.equal(after, s.bv(SIZE, 16)), s.a.land(equal))))
    # A differing byte after an identical prefix yields its exact index, including
    # every possible first difference. The same-index equivalence is checked in
    # one query with an independently assembled forward prefix predicate.
    prefix = s.a.equal(s.bv(0), s.bv(0))
    first = []
    for i, eq in enumerate(equal):
        first.append(s.a.iff(s.a.equal(after, s.bv(i, 16)), s.a.land([prefix, s.a.lnot(eq)])))
        prefix = s.a.land([prefix, eq])
    s.claims.append(("identified all first unequal positions",
                     s.a.land(first)))
    return finish(s)


def mutations(raw, static):
    # Each control runs the original semantic proof on one changed instruction
    # in private memory. Rejection by the outer whole-file hash would be vacuous.
    word_cases = [
        ("shift_anchor_address", 0x38308C, 0x913C4C21, 0x913C5021,
         caller, "selected PKI call x1"),
        ("shorten_anchor", 0x3830A0, 0x528042A2, 0x52804282,
         caller, "selected PKI call x2"),
        ("discard_length_check", 0x3898E4, 0x54000381, 0xD503201F,
         lambda b: prologue(b, "length_mismatch"), "guard successor"),
        ("reverse_byte_equality", 0x3898FC, 0x540002C1, 0x540002C0,
         lambda b: comparison(b, False), "first difference selects Root rejection"),
        ("decrement_by_two", 0x389900, 0xF1000442, 0xF1000842,
         lambda b: comparison(b, True), "strictly decreased remaining length"),
        # The representative i=37 takes the back-edge in both programs. Only
        # the solver detects the failing i=532 case in the quantified claim.
        ("continue_after_final_match", 0x389904, 0x54FFFF61, 0x17FFFFFB,
         lambda b: comparison(b, True), "unproved exact equal-byte successor"),
        ("change_Root_reason", 0x389954, 0x52800049, 0x52800069,
         lambda b: exit_path(b, "root"), "original Rust rejection code"),
        ("skip_profile_entry", 0x389928, 0x94066831, 0x94066832,
         matched_profile, "original certificate profile parser entry"),
        ("reverse_approval_rejection", 0x3830B4, 0xB4001C68, 0xB5001C68,
         returned_to_caller, "ordinary approval failure branch"),
    ]
    outcomes = {}
    for name, pc, old, new, test, expected in word_cases:
        [at] = [off + pc - base for base, _, off, size, flags in static.segments
                if flags == 5 and base <= pc <= base + size - 4]
        changed = bytearray(raw)
        require(struct.unpack_from("<I", changed, at)[0] == old, "different control origin")
        struct.pack_into("<I", changed, at, new)
        try:
            test(bytes(changed))
        except Counterexample as exc:
            require(expected in str(exc), f"{name} failed at wrong assertion: {exc}")
            outcomes[name] = {"pc": hex(pc), "assertion": expected}
        else:
            raise ValueError(f"semantic control passed: {name}")
    return outcomes


def hash_file(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def check(root, elf):
    global Slice, MemoryAccess, Counterexample
    sys.path.insert(0, str(root / "proof/nsm-issuer"))
    import triton
    from triton import MemoryAccess
    from response_loops import Slice
    from request_execution import Counterexample

    raw = elf.read_bytes()
    require(digest(raw) == CLIENT, "unselected client ELF")
    layout = json.loads((root / "proof/client-approval/layout.json").read_text())
    static = Slice(raw, ENTRY)
    bound = layout["path_verify"]
    require(int(bound["pc"], 16) == ENTRY and
            digest(static.static(ENTRY, bound["bytes"], 5)) == bound["sha256"],
            "different linked verification body")
    der = (root / "tee/nitro/aws-root.der").read_bytes()
    require(len(der) == SIZE and digest(der) == ANCHOR_HASH and
            static.static(ANCHOR, SIZE, 4) == der, "different embedded AWS trust anchor")
    cases = {"actual_approval_call": caller(raw)}
    cases.update({f"entry_{a}": prologue(raw, a) for a in ("empty", "too_many", "length_mismatch", "compare")})
    cases.update({f"byte_{a}": comparison(raw, a == "equal") for a in ("unequal", "equal")})
    cases.update({f"return_{a}": exit_path(raw, a) for a in ("empty", "too_many", "root")})
    cases["original_profile_call"] = matched_profile(raw)
    cases["rejection_in_approval"] = returned_to_caller(raw)
    cases["first_mismatch_or_identical"] = fold_533(raw, der)
    controls = mutations(raw, static)
    inputs = ["proof/nsm-issuer/request_execution.py", "proof/nsm-issuer/response_loops.py",
              "proof/nsm-issuer/wire_vectors.py", "proof/client-approval/approval.py",
              "proof/client-approval/layout.json", "tee/boundary/src/attestation_path.rs",
              "tee/nitro/aws-root.der"]
    parent = "proof/client-approval/evidence.json"
    parent_hash = hash_file(root / parent)
    require(parent_hash == "b1da23377b8a32395910fe41a0a59e75458107eebd4e329b76a74d7146b2b706",
            "different upstream approval proof")
    module_path = Path(inspect.getfile(triton))
    libraries = module_path.with_name("triton_library.libs")
    tools = {"triton": hash_file(module_path)}
    tools.update({p.name: hash_file(p) for p in libraries.glob("*.so*") if p.is_file()})
    require(tools["triton"] == "2919f08b961f05575f9f59e1f3f432c0cd0d22f689242fdfb15a9fdaba622b0f"
            and tools["libbitwuzla-495c4b8f.so.0"] == "457bec64965a803d45b821af6ffc5e03fba1803bb6d1a8a9b727dcff827862c2"
            and tools["libz3-b6cc142a.so"] == "0c8462f8f5cbfff5e5b5461915a85103a56c1959d1da81a1eafcad7cb47dd528",
            "different symbolic executor or solver libraries")
    linked = {}
    for name, pc, length in (("caller_root_args", CALL, RETURN-CALL),
                             ("caller_error_consumer", RETURN, 12),
                             ("path_verify", ENTRY, bound["bytes"]),
                             ("guard_through_profile_and_error_return", ENTRY, 0x389980-ENTRY)):
        linked[name] = {"pc": hex(pc), "bytes": length, "sha256": digest(static.static(pc,length,5))}
    return {
        "schema": "arm64-client-first-ca-root-guard-v1",
        "client_sha256": CLIENT, "checker_sha256": hash_file(Path(__file__)),
        "parents_sha256": {parent: parent_hash},
        "inputs_sha256": {p: hash_file(root / p) for p in inputs}, "tools_sha256": tools,
        "linked": linked, "solvers": ["Z3", "Bitwuzla"],
        "embedded_root": {"address": hex(ANCHOR), "bytes": SIZE, "sha256": ANCHOR_HASH},
        "result": {"empty_reason": 0, "over_16_reason": 1, "root_reason": 2,
                   "guarded_bundle_count": [1, 16], "all_first_mismatch_positions": SIZE,
                   "rejected_result_u64_at_0": 0, "rejection_reason_offset": 8,
                   "matched_first_profile_call": hex(PROFILE), "failure_return": hex(RETURN),
                   "caller_reject_branch": hex(APP_REJECT), "native_frame_bytes": FRAME,
                   "later_acceptance_established": False, "live_attestation_checked": False},
        "cases": cases, "semantic_controls": controls,
        "premises": ["Ordinary fault-free AArch64 execution from the bound approval call; valid aligned stack and Rust descriptors.",
                     "For count 1..16 the first descriptor is readable; equal-length input has 533 stable readable bytes.",
                     "Input and pinned read-only image are stable throughout comparison; writable owned frame and result storage do not alias the inputs.",
                     "The two transfer rules are instantiated at ascending indices 0..532. Equality reaches the parser entry; its completion and later checks are separate."],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--elf", type=Path, required=True)
    form = parser.add_mutually_exclusive_group()
    form.add_argument("--write", type=Path)
    form.add_argument("--check", type=Path)
    args = parser.parse_args()
    result = check(args.root.resolve(), args.elf)
    blob = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.check:
        require(args.check.read_text() == blob, "different root guard result")
    elif args.write:
        args.write.write_text(blob)
    else:
        sys.stdout.write(blob)
