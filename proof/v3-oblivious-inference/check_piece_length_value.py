"""Refine native charged_length using the gathered Row ABI and the four scan tuples.

The Full view, credit cell, caller stack and callee outputs have distinct live
storage under the Rust/SysV contracts. Each call forgets caller-saved registers.
The scan results may be arbitrary; their correspondence to the input text is
proved separately by the 261-step scan transition and its source invariant.
"""
import re

from check_client_reply import solve
from check_pack_bounds import solver_path
from check_table_values import lift, query
from check_token import Lift, bv
from check_wipe import block


def specification(machine):
    lines = machine.lines
    for row in ("a","b","c"):
        machine.var(row)
        lines += [f"(assert (= (bvand {row} {bv(0x010101ffffffffff,64)}) {row}))",
                  f"(define-fun cp_{row} () (_ BitVec 32) ((_ extract 31 0) {row}))",
                  f"(define-fun width_{row} () (_ BitVec 64) ((_ zero_extend 56) ((_ extract 39 32) {row})))"]
    lines += [
        "(define-fun lower ((v (_ BitVec 32))) (_ BitVec 32) "
        "(ite (and (bvule #x00000041 v) (bvule v #x0000005a)) (bvadd v #x00000020) v))",
        "(define-fun s () (_ BitVec 32) (lower cp_b))",
        "(define-fun v () (_ BitVec 32) (lower cp_c))",
        "(define-fun two () Bool (and (= cp_a #x00000027) "
        "(or (= s #x00000073) (= s #x00000074) (= s #x0000006d) (= s #x00000064) (= cp_b #x0000017f))))",
        "(define-fun three () Bool (and (= cp_a #x00000027) "
        "(or (and (or (= s #x00000072) (= s #x00000076)) (= v #x00000065)) "
        "(and (= s #x0000006c) (= v #x0000006c)))))",
        f"(define-fun word_start () (_ BitVec 64) (ite (and (distinct n {bv(0,64)}) "
        "(distinct cp_a #x0000000d) (distinct cp_a #x0000000a) "
        f"(= ((_ extract 40 40) a) #b0) (= ((_ extract 48 48) a) #b0)) {bv(1,64)} {bv(0,64)}))",
        f"(define-fun punct_start () (_ BitVec 64) (ite (= cp_a #x00000020) {bv(1,64)} {bv(0,64)}))",
        "(define-fun number () Bool (= ((_ extract 48 48) a) #b1))",
    ]
    for name in ("letters","punct","lines","spaces"):
        for field in ("count","used","previous","last"):
            machine.var(name+"_"+field)
    lines += [
        f"(define-fun whitespace () (_ BitVec 64) (ite (and (bvult spaces_used n) (bvugt spaces_count {bv(1,64)})) spaces_previous spaces_used))",
        f"(define-fun base () (_ BitVec 64) (ite (distinct spaces_last {bv(0,64)}) spaces_last (ite (distinct spaces_count {bv(0,64)}) whitespace width_a)))",
        "(define-fun ordinary () (_ BitVec 64) (ite (bvugt letters_count word_start) letters_used "
        "(ite number width_a (ite (bvugt punct_count punct_start) lines_used base))))",
        f"(define-fun expected () (_ BitVec 64) (ite two (bvadd width_a width_b) (ite three {bv(3,64)} ordinary)))",
    ]


def lifted(body,gather,scan):
    m = Lift()
    m.var("n")
    m.var("credits")
    m.lines.append(f"(assert (bvugt credits {bv(0,64)}))")
    for reg,name in (("%rdi","descriptor"),("%rsi","budget"),("%rsp","frame")):
        m.write(reg,m.var(name),64)
    m.write("0x8(%rdi)","n",64)
    m.write("credit_cell","credits",64)
    specification(m)
    checks = []
    def equal(reg, expected):
        checks.append(f"(= {m.read(reg,64)} {expected})")

    # The pinned prologue reserves 0xa8 bytes. Frame is RSP thereafter.
    b = min(body)
    block(body,b,"push %rbp\npush %r15\npush %r14\npush %r13\npush %r12\npush %rbx\nsub $0xa8,%rsp")
    block(body,b+0x1d,"decq (%rsi)")
    gathers = [(0x22,"a",bv(0,64)),(0x38,"b","width_a"),(0x50,"c","(bvadd width_a width_b)")]
    scans = [(0x13b,"letters",0x48,"word_start"),(0x15a,"punct",0x68,"punct_start"),
             (0x179,"lines",0x88,"punct_count"),(0x18d,"spaces",0x10,bv(0,64))]
    call_offsets = {offset for offset,_,_ in gathers} | {offset for offset,_,_,_ in scans}
    for pc,(end,asm) in body.items():
        offset = pc-b
        if not 0x11 <= offset < 0x2a8:
            continue
        # All dereferences outside the two entry fields refer to independent
        # fixed stack words. The one bool at byte 15 lies between those words.
        if "(" in asm and not asm.startswith("lea "):
            if offset == 0x14:
                block(body,pc,"mov 0x8(%rdi),%rbp")
            elif offset != 0x1d:
                addresses = re.findall(r"(?:0x[0-9a-f]+)?\([^)]*\)",asm)
                assert len(addresses) == 1
                match = re.fullmatch(r"(0x[0-9a-f]+)?\(%rsp\)",addresses[0])
                assert match
                stack = int(match[1] or "0",16)
                assert 0 <= stack < 0xa8 and stack != 8 and (stack % 8 == 0 or stack == 15)
                if stack == 15:
                    assert asm in ("mov %sil,0xf(%rsp)", "movzbl 0xf(%rsp),%eax")
        if offset in call_offsets:
            if offset <= 0x50:
                _,name,relative = next(item for item in gathers if item[0]==offset)
                block(body,pc,f"call {gather:x}")
                equal("%rdi","descriptor")
                equal("%rsi",relative)
            else:
                kind, (_,name,slot,start) = next((i,item) for i,item in enumerate(scans) if item[0]==offset)
                block(body,pc,f"call {scan:x}")
                equal("%rdi",f"(bvadd frame {bv(slot,64)})")
                equal("%rsi","descriptor")
                equal("%rdx",start)
                equal("%rcx",bv(kind,64))
            for reg in ("rax","rcx","rdx","rsi","rdi","r8","r9","r10","r11"):
                m.write("%"+reg,m.var(f"call_{offset}_{reg}"),64)
            m.flags = None
            if offset <= 0x50:
                m.write("%rax",name,64)
            else:
                for i,field in enumerate(("count","used","previous","last")):
                    m.write(f"{slot+8*i:#x}(%rsp)",name+"_"+field,64)
        elif asm == "decq (%rsi)":
            equal("%rsi","budget")
            m.write("credit_cell",f"(bvsub {m.read('credit_cell',64)} {bv(1,64)})",64)
        elif asm.startswith("movabs "):
            src,dst = asm.split()[1].split(",")
            m.write(dst,m.read(src,64),64)
        elif asm.startswith("setae "):
            m.write(asm.split()[1],f"(ite {m.flags[1]} #x00 #x01)",8)
        elif asm.startswith("neg "):
            dst = asm.split()[1]
            old = m.read(dst,64)
            lift(m,body,offset,end-b)
            m.flags = (f"(= {old} {bv(0,64)})",f"(distinct {old} {bv(0,64)})")
        else:
            lift(m,body,offset,end-b)
    equal("%rax","expected")
    equal("credit_cell",f"(bvsub credits {bv(1,64)})")
    block(body,b+0x2a8,"add $0xa8,%rsp\npop %rbx\npop %r12\npop %r13\npop %r14\npop %r15\npop %rbp\nret")
    return query(m,checks)


def check(body,gather,scan):
    solver = solver_path()
    solve(solver,lifted(body,min(gather),min(scan)),["sat","unsat"])
    # Lose long-s, treat LF as a prefixable non-letter, start newline scan
    # at the wrong count, swap whitespace boundaries and change contraction width.
    for offset,original,wrong in (
            (0xc4,"cmp $0x17f,%r13d","cmp $0x17e,%r13d"),
            (0x10c,"cmp $0xa,%r15d","cmp $0xb,%r15d"),
            (0x15f,"mov 0x68(%rsp),%rdx","mov 0x70(%rsp),%rdx"),
            (0x1af,"mov 0x20(%rsp),%rdx","mov 0x18(%rsp),%rdx"),
            (0x1d4,"mov 0x28(%rsp),%rcx","mov 0x18(%rsp),%rcx"),
            (0x281,"xor $0x3,%rcx","xor $0x2,%rcx")):
        pc = min(body)+offset
        block(body,pc,original)
        changed = body.copy()
        changed[pc] = body[pc][0],wrong
        solve(solver,lifted(changed,min(gather),min(scan)),["sat","sat"])
