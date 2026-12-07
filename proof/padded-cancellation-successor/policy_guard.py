"""Bind the semantic allowlist to all instructions of the selected native policy check."""
import subprocess


def verify(snapshot, symbol, disassemble, sequence, solver):
    pc, size = symbol("confined_boundary::policy::check", exact=True)
    digest, dsize = symbol("confined_boundary::same_digest", exact=True)
    def ops(text):
        result = []
        for line in text.strip().splitlines():
            mnemonic, _, operands = line.strip().partition(" ")
            result.append((mnemonic, operands))
        return result
    sequence(disassemble(snapshot, digest, dsize), 0, *ops("""
        ldp x8, x11, [x1]
        ldp x9, x10, [x0]
        ldp x12, x13, [x1, #16]
        cmp x9, x8
        ldp x8, x9, [x0, #16]
        ccmp x10, x11, #0x0, eq
        ccmp x8, x12, #0x0, eq
        ccmp x9, x13, #0x0, eq
        cset w0, eq
        ret
    """))
    if dsize != 40:
        raise ValueError("digest comparison extent changed")
    # The two loops use an increasing index and a decreasing remaining
    # count respectively. All four lengths were checked positive on entry.
    expected = ops("""
        ldr x9, [x0, #8]
        cbz x9, #0x55ebe0
        ldr x10, [x0, #24]
        cbz x10, #0x55ebe8
        ldr x8, [x2, #8]
        cbz x8, #0x55ebf0
        ldr x13, [x2, #24]
        cbz x13, #0x55ebf8
        cmp x9, x8
        b.ne #0x55ec00
        stp x29, x30, [sp, #-48]!
        stp x22, x21, [sp, #16]
        stp x20, x19, [sp, #32]
        mov x29, sp
        ldr x8, [x0]
        ldr x11, [x0, #16]
        mov x15, xzr
        ldr x14, [x2]
        ldr x12, [x2, #16]
        ldrb w16, [x8, x15]
        ldrb w17, [x14, x15]
        cmp w16, w17
        b.ne #0x55ec08
        add x15, x15, #0x1
        cmp x9, x15
        b.ne #0x55eb88
        cmp x10, x13
        b.ne #0x55ec1c
        ldrb w13, [x11], #1
        ldrb w14, [x12], #1
        cmp w13, w14
        b.ne #0x55ec1c
        subs x10, x10, #0x1
        b.ne #0x55ebac
        ldrb w10, [x2, #41]
        tbz w10, #0, #0x55ec30
    """)
    ret = ops("ldp x20, x19, [sp, #32]\nldp x22, x21, [sp, #16]\nldp x29, x30, [sp], #48\nret")
    def refusal(tag, cleanup):
        expected.append(("mov", "w0, "+(f"#{tag:#x}" if tag else "wzr")))
        expected.extend(ret if cleanup else [("ret","")])
    refusal(6, True)
    for tag in range(5):
        refusal(tag, False)
    refusal(4, True)
    refusal(5, True)
    platform = b"aws-nitro-enclaves-v1"
    expected.extend([("cmp",f"x9, #{len(platform):#x}"), ("b.ne","#0x55ed54")])
    for i, byte in enumerate(platform):
        reg = "w8" if i == len(platform)-1 else "w9"
        addr = "[x8]" if i == 0 else f"[x8, #{i}]"
        expected.extend([("ldrb",f"{reg}, {addr}"), ("cmp",f"{reg}, #{byte:#x}"), ("b.ne","#0x55ed54")])
    expected.extend(ops("ldrb w8, [x2, #40]\ncmp w8, #0x1\nb.eq #0x55ed8c"))
    refusal(8, True)
    expected.extend(ops("ldrb w8, [x2, #42]\ncbz w8, #0x55ed78\nldrb w8, [x2, #40]\ncbz w8, #0x55ed8c"))
    refusal(8, True)
    refusal(7, True)
    expected.extend(ops("ldr x20, [x0, #32]\nmov x22, x1\nmov x0, x1\nmov x21, x2\nmov x19, x3\nmov x1, x20"))
    for i in range(4):
        if i:
            expected.extend([("add",f"x0, x22, #{32*i:#x}"), ("add",f"x1, x20, #{32*i:#x}")])
        expected.extend([("bl",f"#{digest:#x}"), ("cbz","w0, #0x55ee04")])
    expected.extend(ops(f"ldr x0, [x21, #32]\nmov x1, x19\nbl #{digest:#x}\nmov w8, #0xa\ncmp w0, #0x0\ncsinv w0, w8, wzr, eq"))
    expected.extend(ret)
    refusal(9, True)
    if len(expected)*4 != size:
        raise ValueError("incomplete selected policy predicate")
    sequence(disassemble(snapshot, pc, size), 0, *expected)
    # Prove both loop counters move strictly and agree on the exit step.
    # For equal bytes the invariant extends by one; an unequal load exits.
    q = """(set-logic QF_BV)
(declare-const i (_ BitVec 64))
(declare-const n (_ BitVec 64))
(define-fun next () (_ BitVec 64) (bvadd i (_ bv1 64)))
(define-fun left () (_ BitVec 64) (bvsub n i))
(define-fun rem () (_ BitVec 64) (bvsub left (_ bv1 64)))
(assert (bvult i n))
(push)
(assert (not (and (bvugt next i) (bvule next n) (bvult rem left)
               (= rem (bvsub n next)) (= (= next n) (= rem (_ bv0 64))))))
(check-sat)
(pop)
(push)
(assert (distinct (= next n) (= left (_ bv0 64))))
(check-sat)
(pop)
(declare-const a (_ BitVec 256))
(declare-const b (_ BitVec 256))
(define-fun low () Bool (= ((_ extract 63 0) a) ((_ extract 63 0) b)))
(define-fun z1 () Bool (ite low (= ((_ extract 127 64) a) ((_ extract 127 64) b)) false))
(define-fun z2 () Bool (ite z1 (= ((_ extract 191 128) a) ((_ extract 191 128) b)) false))
(define-fun z3 () Bool (ite z2 (= ((_ extract 255 192) a) ((_ extract 255 192) b)) false))
(push)
(assert (distinct z3 (= a b)))
(check-sat)
(pop)
(assert (distinct z2 (= a b)))
(check-sat)
"""
    if subprocess.check_output([solver, "-in"], input=q, text=True).splitlines() != ["unsat","sat","unsat","sat"]:
        raise ValueError("failed native slice-loop induction or early-exit control")
    return {"predicate_pc":hex(pc), "predicate_instructions":size//4, "digest_comparison_pc":hex(digest),
            "deployment_digest_count":4, "binding_bytes":32, "success_low_byte":255,
            "byte_loop_step":"unsat", "wrong_exit_control":"sat",
            "digest_equivalence":"unsat", "omitted_digest_word_control":"sat"}
