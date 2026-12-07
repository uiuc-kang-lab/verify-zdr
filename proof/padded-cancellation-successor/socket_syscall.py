"""Check the linked musl socket entry, cancellation point and returned Linux status."""
import subprocess


def check_errno_range(solver):
    # CMN X0,#4096 sets carry on unsigned overflow and zero on an exact zero sum.
    query = """(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(define-fun sum () (_ BitVec 64) (bvadd x (_ bv4096 64)))
(define-fun carry () Bool (bvult sum x))
(define-fun error () Bool (and (bvsle (_ bv18446744073709547521 64) x) (bvslt x (_ bv0 64))))
(push)
(assert (distinct (and carry (distinct sum (_ bv0 64))) error))
(check-sat)
(pop)
(push)
(assert (distinct carry error))
(check-sat)
(pop)
"""
    answers = subprocess.check_output([solver, "-in"], input=query, text=True).splitlines()
    if answers != ["unsat", "sat"]:
        raise ValueError("Linux errno range or zero-flag control failed")


def verify(snapshot, lookup, disassemble, sequence, client):
    def symbol(name):
        return lookup(name, exact=True)
    def at(pc):
        return f"#{pc:#x}"
    def instructions(name):
        return disassemble(snapshot, *symbol(name))
    cp = symbol("__syscall_cp")[0]
    cp_c = symbol("__syscall_cp_c")[0]
    cancel = symbol("__cancel")[0]
    finish = symbol("__syscall_ret")[0]
    entry = {}
    for reading, libc, transport in [(True,0x5a0354 if client else 0xb8a8ec,"recvfrom"),
                                     (False,0x5a1650 if client else 0xb8a934,"sendto")]:
        target = symbol(transport)[0]
        sequence(disassemble(snapshot,libc,12),0,("mov",("x5" if reading else "w5")+", #0x0"),
                 ("mov","x4, #0x0"),("b",at(target)))
        number = 207 if reading else 206
        sequence(instructions(transport),0,("mov","x8, x1"),("mov","x7, x4"),("stp","x29, x30, [sp, #-16]!"),
                 ("mov","w6, w3"),("sxtw","x1, w0"),("mov","x29, sp"),("mov","x3, x2"),("sxtw","x4, w6"),
                 ("mov","x2, x8"),("mov","x6, x5" if reading else "w6, w5"),("mov","x5, x7"),("mov", f"x0, #{number:#x}"),
                 ("bl",at(cp)),("ldp","x29, x30, [sp], #16"),("b",at(finish)))
        entry[transport] = number
    sequence(instructions("__syscall_cp"),0,("b",at(cp_c)))
    dispatch = instructions("__syscall_cp_c")
    asm = int(dispatch[0x50][1][1:], 16)
    sequence(dispatch,0,("stp","x29, x30, [sp, #-32]!"),("mov","x7, x6"),("mov","x29, sp"),
             ("stp","x19, x20, [sp, #16]"),("mov","x19, x0"),("mrs","x20, tpidr_el0"),
             ("ldurb","w8, [x20, #-152]"),("sub","x0, x20, #0xc8"),("ands","w8, w8, #0xff"),
             ("b.eq",at(cp_c+0x34)),("cmp","x19, #0x39"),("ccmp","w8, #0x1, #0x4, ne"),("b.eq",at(cp_c+0x84)),
             ("mov","x6, x5"),("add","x0, x0, #0x2c"),("mov","x5, x4"),("mov","x4, x3"),
             ("mov","x3, x2"),("mov","x2, x1"),("mov","x1, x19"),("bl",at(asm)),
             ("cmp","x19, #0x39"),("ccmn","x0, #0x4, #0x0, ne"),("b.ne",at(cp_c+0xa4)),
             ("ldur","w0, [x20, #-156]"),("cbz",f"w0, {at(cp_c+0xb0)}"),("ldurb","w0, [x20, #-152]"),
             ("and","w0, w0, #0xff"),("cmp","w0, #0x1"),("b.eq",at(cp_c+0xb0)),
             ("ldp","x19, x20, [sp, #16]"),("ldp","x29, x30, [sp], #32"),("b",at(cancel)),
             ("mov","x0, x1"),("mov","x8, x19"),("mov","x1, x2"),("mov","x2, x3"),("mov","x3, x4"),
             ("mov","x4, x5"),("mov","x5, x6"),("svc","#0x0"),("ldp","x19, x20, [sp, #16]"),
             ("ldp","x29, x30, [sp], #32"),("ret",""),("mov","x0, #0xfffffffffffffffc"),("b",at(cp_c+0xa4)))
    sequence(disassemble(snapshot,asm,48),0,("ldr","w0, [x0]"),("cbnz",f"w0, {at(asm+44)}"),
             ("mov","x8, x1"),("mov","x0, x2"),("mov","x1, x3"),("mov","x2, x4"),("mov","x3, x5"),
             ("mov","x4, x6"),("mov","x5, x7"),("svc","#0x0"),("ret",""),("b",at(cancel)))
    sequence(instructions("__cancel"),0,("mrs","x1, tpidr_el0"),("ldurb","w0, [x1, #-152]"),
             ("tst","w0, #0xff"),("b.eq",at(cancel+0x2c)),("ldurb","w0, [x1, #-151]"),("tst","w0, #0xff"),
             ("b.ne",at(cancel+0x2c)),("mov","w2, #0x1"),("mov","x0, #0xffffffffffffff83"),
             ("sturb","w2, [x1, #-152]"),("ret",""),("stp","x29, x30, [sp, #-16]!"),
             ("mov","x0, #0xffffffffffffffff"),("mov","x29, sp"),("bl",at(symbol("pthread_exit")[0])))
    errno = symbol("__errno_location")[0]
    sequence(instructions("__syscall_ret"),0,("stp","x29, x30, [sp, #-32]!"),("cmn","x0, #0x1, lsl #12"),
             ("mov","x29, sp"),("str","x19, [sp, #16]"),("mov","x19, x0"),("b.hi",at(finish+0x24)),
             ("ldr","x19, [sp, #16]"),("ldp","x29, x30, [sp], #32"),("ret",""),("bl",at(errno)),
             ("mov","x1, x0"),("neg","w19, w19"),("mov","x0, #0xffffffffffffffff"),("str","w19, [x1]"),
             ("b",at(finish+0x18)))
    sequence(instructions("__errno_location"),0,("mrs","x0, tpidr_el0"),("sub","x0, x0, #0xa4"),("ret",""))
    return {"linux_syscall_numbers":entry, "svc_pcs":[hex(cp_c+0xa0),hex(asm+36)],
            "errno_tls_offset":-164,"cancellation_errno":125,"thread_exit_pc":hex(symbol("pthread_exit")[0])}
