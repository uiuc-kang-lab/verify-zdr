"""Check the retained client's bounded unbuffered stdin loop and file adapter."""
import subprocess


def verify(snapshot, symbol, disassemble, sequence, solver):
    def function(name):
        return symbol(name, exact=True)
    def target(name):
        return f"#{function(name)[0]:#x}"
    file_read = "<std::fs::File as alloc::io::read::Read>::read"
    fpc, size = function(file_read)
    f = disassemble(snapshot, fpc, size)
    tcp_pc, tcp_size = function("<std::net::tcp::TcpStream as core::io::write::Write>::write")
    tcp = disassemble(snapshot, tcp_pc, tcp_size)
    sequence(f, 0, ("stp","x29, x30, [sp, #-32]!"), ("stp","x20, x19, [sp, #16]"),
             ("mov","x29, sp"), ("ldr","w0, [x0]"), ("bl",target("read")))
    # The result conversion is identical to the already checked TCP write
    # adapter. Internal edges move by the difference in the call-return PCs.
    if size-20 != tcp_size-24:
        raise ValueError("inconsistent file read return adapter extent")
    for offset in range(20, size, 4):
        op, args = tcp[offset+4]
        if op in ("b", "b.eq", "b.ne"):
            args = f"#{int(args[1:],16)-tcp_pc-4+fpc:#x}"
        sequence(f, offset, (op,args))
    sequence(disassemble(snapshot, *function("read")), 0,
             ("stp","x29, x30, [sp, #-16]!"), ("mov","x4, x1"), ("mov","x3, x2"), ("mov","x29, sp"),
             ("sxtw","x1, w0"), ("mov","x2, x4"), ("mov","x6, #0x0"), ("mov","x5, #0x0"), ("mov","x4, #0x0"),
             ("mov","x0, #0x3f"), ("bl",target("__syscall_cp")), ("ldp","x29, x30, [sp], #16"), ("b",target("__syscall_ret")))
    pc, size = function("nitro_client::read_prompt::<std::fs::File>")
    ops = disassemble(snapshot, pc, size)
    def edge(offset):
        return f"#{pc+offset:#x}"
    sequence(ops, 0, ("sub","sp, sp, #0x70"), ("stp","x29, x30, [sp, #16]"), ("str","x27, [sp, #32]"),
             ("stp","x26, x25, [sp, #48]"), ("stp","x24, x23, [sp, #64]"), ("stp","x22, x21, [sp, #80]"),
             ("stp","x20, x19, [sp, #96]"), ("add","x29, sp, #0x10"))
    sequence(ops, 0x20, ("mov","w21, w1"), ("mov","x20, x0"), ("bl",target("__rustc::__rust_no_alloc_shim_is_unstable_v2")),
             ("mov","w0, #0x4001"), ("mov","w1, #0x1"), ("bl",target("__rustc::__rust_alloc_zeroed")),
             ("cbz","x0, "+edge(0x1f0)), ("mov","x19, x0"), ("mov","x22, xzr"), ("mov","x23, sp"),
             ("mov","w24, #0x4001"), ("mov","w25, #0x3"), ("str","w21, [x29, #28]"), ("b",edge(0x60)),
             ("cmp","x22, #0x4, lsl #12"), ("b.hi",edge(0x134)), ("add","x0, x29, #0x1c"), ("add","x1, x19, x22"),
             ("sub","x2, x24, x22"), ("sub","x21, x24, x22"), ("bl",target(file_read)), ("cmp","x0, #0x1"),
             ("b.ne",edge(0xa0)), ("and","x26, x1, #0x3"), ("cmp","x26, #0x1"), ("b.gt",edge(0xb4)))
    sequence(ops, 0xa0, ("cmp","x21, x1"), ("b.lo",edge(0x148)), ("cbz","x1, "+edge(0x1d8)),
             ("add","x22, x22, x1"), ("b",edge(0x58)), ("cmp","x26, #0x2"), ("b.ne",edge(0xfc)),
             ("lsr","x21, x1, #32"), ("mov","x27, x1"), ("bl",target("core::io::error::os_functions::get_os_functions")),
             ("ldr","x8, [x0, #8]"), ("mov","w0, w21"), ("blr","x8"), ("mov","x1, x27"),
             ("and","w8, w0, #0xff"), ("cmp","w8, #0x23"), ("b.eq",edge(0x10c)), ("b",edge(0x160)))
    sequence(ops, 0x10c, ("sub","x8, x26, #0x2"), ("cmp","x8, #0x2"), ("b.lo",edge(0x58)))
    sequence(ops, 0x134, ("adrp","x1, #0x201000"), ("add","x1, x1, #0x0"), ("mov","w0, #0x2a"),
             ("mov","w2, #0xf"), ("b",edge(0x158)), ("adrp","x1, #0x203000"), ("add","x1, x1, #0x7b8"),
             ("mov","w0, #0x15"), ("mov","w2, #0x20"), ("bl","#0x561ae8"), ("mov","x1, x0"))
    sequence(ops, 0x160, ("ldr","w0, [x29, #28]"), ("mov","x8, #0xffffffffffffffff"), ("stp","x8, x1, [x20]"),
             ("bl",target("close")))
    for off in (0x170, 0x18c):
        sequence(ops, off, ("mov","x8, xzr"), ("mov","w9, #0x4001"), ("mov","x10, x8"), ("add","x8, x8, #0x1"),
                 ("cmp","x8, x9"), ("strb","wzr, [x19, x10]"), ("b.ne",edge(off+8)))
    sequence(ops, 0x1a8, ("mov","x0, x19"), ("mov","w1, #0x4001"), ("mov","w2, #0x1"),
             ("bl",target("__rustc::__rust_dealloc")), ("ldp","x20, x19, [sp, #96]"), ("ldr","x27, [sp, #32]"),
             ("ldp","x22, x21, [sp, #80]"), ("ldp","x24, x23, [sp, #64]"), ("ldp","x26, x25, [sp, #48]"),
             ("ldp","x29, x30, [sp, #16]"), ("add","sp, sp, #0x70"), ("ret",""))
    sequence(ops, 0x1d8, ("ldr","w0, [x29, #28]"), ("bl",target("close")), ("mov","w8, #0x4001"),
             ("str","x22, [x20, #16]"), ("stp","x8, x19, [x20]"), ("b",edge(0x1b8)))
    # A positive bounded progress count never wraps or exceeds the reserved
    # buffer. Crossing the normal limit consumes its single extra byte.
    query = """(set-logic QF_BV)
(declare-const used (_ BitVec 64))
(declare-const n (_ BitVec 64))
(define-fun cap () (_ BitVec 64) (_ bv16385 64))
(define-fun next () (_ BitVec 64) (bvadd used n))
(assert (bvult used cap))
(assert (bvugt n (_ bv0 64)))
(assert (bvule n (bvsub cap used)))
(push)
(assert (not (and (bvugt next used) (bvule next cap)
              (= (bvugt next (_ bv16384 64)) (= next cap)))))
(check-sat)
(pop)
(assert (distinct (bvuge next (_ bv16384 64)) (= next cap)))
(check-sat)
"""
    if subprocess.check_output([solver, "-in"], input=query, text=True).splitlines() != ["unsat", "sat"]:
        raise ValueError("bounded prompt cursor or exact-limit control failed")
    return {"reader_pc":hex(pc), "file_read_pc":hex(fpc), "linux_read":63, "allocation":16385,
            "exact_limit_requires_eof":16384, "cursor_invariant":"unsat", "early_full_control":"sat"}
