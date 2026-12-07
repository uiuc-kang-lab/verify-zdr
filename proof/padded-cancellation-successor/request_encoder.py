"""Check the measured client encoder's complete admission and serialization paths."""
import subprocess


def verify(snapshot, symbol, disassemble, sequence, solver, request):
    pc, size = symbol("confined_nitro::protocol::encode_request", exact=True)
    ops = disassemble(snapshot, pc, size)
    def at(address):
        return f"#{address:#x}"
    def callee(name):
        return at(symbol(name, exact=True)[0])
    restore = [("ldp", "x20, x19, [sp, #48]"), ("ldp", "x22, x21, [sp, #32]"),
               ("ldp", "x24, x23, [sp, #16]"), ("ldp", "x29, x30, [sp], #64"), ("ret", "")]
    sequence(ops, 0, ("stp","x29, x30, [sp, #-64]!"), ("stp","x24, x23, [sp, #16]"),
             ("stp","x22, x21, [sp, #32]"), ("stp","x20, x19, [sp, #48]"), ("mov","x29, sp"),
             ("sub","x9, x2, #0x101"), ("mov","x20, x8"), ("cmn","x9, #0x101"),
             ("mov","w9, #0x4001"), ("ccmp","x1, x9, #0x2, hi"), ("b.lo",at(pc+0x4c)),
             ("mov","x8, #0xffffffffffffffff"), ("strb","wzr, [x20, #8]"), ("str","x8, [x20]"), *restore)
    sequence(ops, 0x4c, ("mov","x23, x2"), ("mov","x19, x1"), ("mov","x22, x0"), ("add","x21, x1, #0x8"),
             ("bl",callee("__rustc::__rust_no_alloc_shim_is_unstable_v2")), ("add","x0, x19, #0x8"),
             ("mov","w1, #0x1"), ("bl",callee("__rustc::__rust_alloc")), ("cbz","x0, "+at(pc+0xb8)),
             ("mov","w8, #0x4e5a"), ("mov","x24, x0"), ("rev","w9, w23"), ("movk","w8, #0x3152, lsl #16"),
             ("stp","w8, w9, [x0]"), ("cbz","x19, "+at(pc+0x98)), ("add","x0, x24, #0x8"),
             ("mov","x1, x22"), ("mov","x2, x19"), ("bl",at(symbol("memcpy",exact=True)[0])),
             ("add","x8, x19, #0x8"), ("stp","x21, x24, [x20]"), ("str","x8, [x20, #16]"), *restore,
             ("mov","w0, #0x1"), ("mov","x1, x21"), ("bl",callee("alloc::raw_vec::handle_error")))
    # CMN computes (tokens-257)+257. HI requires both carry and a nonzero
    # sum. The CCMP fallback NZCV=2 has C set, so LO fails on that path.
    query = """(set-logic QF_BV)
(declare-const t (_ BitVec 64))
(declare-const n (_ BitVec 64))
(define-fun d () (_ BitVec 64) (bvsub t (_ bv257 64)))
(define-fun sum () (_ BitVec 64) (bvadd d (_ bv257 64)))
(define-fun carry () Bool (bvult sum d))
(define-fun lenok () Bool (bvult n (_ bv16385 64)))
(define-fun actual () Bool (and carry (distinct sum (_ bv0 64)) lenok))
(define-fun allowed () Bool (and (bvule (_ bv1 64) t) (bvule t (_ bv256 64)) (bvule n (_ bv16384 64))))
(push)
(assert (distinct actual allowed))
(check-sat)
(pop)
(assert (distinct (and carry lenok) allowed))
(check-sat)
"""
    if subprocess.check_output([solver, "-in"], input=query, text=True).splitlines() != ["unsat", "sat"]:
        raise ValueError("admission equivalence or zero-token control failed")
    main_pc, main_size = symbol("nitro_client::main", exact=True)
    main = disassemble(snapshot, main_pc, main_size)
    [call] = [offset for offset, ins in main.items() if ins == ("bl",at(pc))]
    sequence(main, call-0x98, ("ldur","w1, [x29, #-44]"), ("add","x0, sp, #0x2d0"),
             ("bl",callee("nitro_client::read_prompt::<std::fs::File>")), ("ldr","x8, [sp, #720]"),
             ("ldr","x28, [sp, #728]"), ("cmn","x8, #0x1"), ("b.eq",at(main_pc+call-0x2c)),
             ("ldr","x1, [sp, #736]"), ("stp","x8, x28, [x29, #-96]"), ("add","x8, sp, #0x2d0"),
             ("mov","x0, x28"), ("stur","x1, [x29, #-80]"), ("bl",callee("core::str::converts::from_utf8")),
             ("ldr","x8, [sp, #720]"), ("ldr","x28, [sp, #728]"), ("ldr","x22, [sp, #736]"),
             ("cbz","x8, "+at(main_pc+call-16)))
    sequence(main, call-16, ("sub","x8, x29, #0x30"), ("mov","x0, x28"), ("mov","x1, x22"),
             ("mov","x2, x26"), ("bl",at(pc)), ("ldur","x8, [x29, #-48]"), ("cmn","x8, #0x1"),
             ("b.eq",at(main_pc+call+0xd0)), ("ldp","x26, x27, [x29, #-40]"))
    sequence(main, call+0x14, ("add","x0, sp, #0x2d0"), ("ldur","q0, [x29, #-96]"),
             ("stp","x8, x26, [x29, #-72]"), ("ldur","x8, [x29, #-80]"), ("stur","x27, [x29, #-56]"),
             ("str","q0, [sp, #720]"), ("str","x8, [sp, #736]"), ("bl",at(0x399164)),
             ("add","x8, sp, #0x2d0"), ("add","x0, sp, #0x19c"), ("add","x1, sp, #0x1a0"))
    sequence(main, call+0x40, ("mov","x2, x26"), ("mov","x3, x27"), ("bl",at(request[0])))
    return {"encoder_pc":hex(pc), "main_call_pc":hex(main_pc+call), "token_range":[1,256],
            "max_prompt_bytes":16384, "record_prefix":"ZNR1", "token_encoding":"u32 big endian",
            "admission_equivalence":"unsat", "missing_zero_test_control":"sat"}
