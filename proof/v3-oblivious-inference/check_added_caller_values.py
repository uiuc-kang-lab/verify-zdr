"""Connect the compiled added-vocabulary selection to every physical schedule row."""
import struct
from pathlib import Path

from check_client_reply import solve
from check_pack_bounds import solver_path
from check_table_values import lift, query
from check_token import Lift, bv, resize
from check_wipe import block


def byte_cmp(m, body, pc, expected, location):
    end = block(body,pc,f"cmpb ${expected:#x},{location}")
    a,b = m.read(location,8), bv(expected,8)
    m.flags = f"(= {a} {b})", f"(bvult {a} {b})"
    return end


def fill_row(body):
    b,m = min(body),Lift()
    for reg,name in (("r12","raw"),("rbp","len"),("r13","i"),("r14","output")):
        m.write("%"+reg,m.var(name),64)
    m.write("%rbx",bv(261,64),64)
    m.write("%r15","(bvsub len i)",64)
    m.write("(%r12,%r13,1)",m.var("byte",8),8)
    m.lines.append(f"(assert (and (bvult i {bv(261,64)}) (bvule len {bv(261,64)})))")
    lift(m,body,0x35,0x3b)
    # Lift the comparison from the literal immediate (including test mutations).
    compare = body[b+0x3b][1]
    immediate = int(compare.split("$")[1].split(",")[0],16)
    byte_cmp(m,body,b+0x3b,immediate,"(%r12,%r13,1)")
    lift(m,body,0x40,0x62)
    n = f"(ite (and (bvult i len) (= byte #x3c)) (bvsub len i) {bv(0,64)})"
    checks = [f"(= {m.read(r,64)} {val})" for r,val in (("%rdi","raw"),("%rsi",bv(261,64)),("%rdx","i"),("%rcx",n))]
    m.write("%eax",m.var("id",32),32)
    m.write("%rdx",m.var("size"),64)
    lift(m,body,0x67,0x71)
    block(body,b+0x71,"dec %r15")
    m.write("%r15",f"(bvsub {m.read('%r15',64)} {bv(1,64)})",64)
    lift(m,body,0x74,0x7f)
    checks.extend([f"(= {m.read('-0x8(%r14)',32)} id)",f"(= {m.read('(%r14)',64)} size)",
                   f"(= {m.read('%r14',64)} (bvadd output {bv(16,64)}))",
                   f"(= {m.read('%r13',64)} (bvadd i {bv(1,64)}))",
                   f"(= {m.read('%r15',64)} (bvsub len (bvadd i {bv(1,64)})))",
                   f"(= {m.flags[0]} (= i {bv(260,64)}))"])
    return query(m,checks)


def selection(body):
    b,m = min(body),Lift()
    for reg,name in (("%r13","prior_size"),("%r12","width"),("%rbp","cursor")):
        m.write(reg,m.var(name),64)
    m.write("%ebx",m.var("prior_id",32),32)
    m.write("%al",resize(m.var("hit",1),1,8),8)
    m.block(body,b+0x7d,b+0x7f)
    pc = b+0x7f
    while pc < b+0x86:
        end,asm = body[pc]
        op,args = asm.split()
        src,dst = args.split(",")
        assert op in ("cmovne","cmove")
        cond = m.flags[0] if op=="cmove" else f"(not {m.flags[0]})"
        bits = 32 if dst=="%ebx" else 64
        m.write(dst,f"(ite {cond} {m.read(src,bits)} {m.read(dst,bits)})",bits)
        pc = end
    lift(m,body,0x86,0x97)
    return query(m,[f"(= {m.read('%ebx',32)} (ite (= hit #b1) ((_ extract 31 0) cursor) prior_id))",
                    f"(= {m.read('%r13',64)} (ite (= hit #b1) width prior_size))",
                    f"(= {m.read('%rbp',64)} (bvsub cursor {bv(1,64)}))",
                    f"(=> (and (bvuge cursor {bv(151643,64)}) (bvule cursor {bv(151668,64)})) "
                    f"(= (or {m.flags[0]} {m.flags[1]}) (= cursor {bv(151643,64)})))"])


def result(body):
    b,m = min(body),Lift()
    for reg,name,bits in (("%r14","len",64),("%r13","size",64),("%ebx","id",32),("0x7(%rsp)","first",8)):
        m.write(reg,m.var(name,bits),bits)
    m.block(body,b+0xdc,b+0xe2)
    byte_cmp(m,body,b+0xe2,0x3c,"0x7(%rsp)")
    lift(m,body,0xe7,0x110)
    gate=f"(and (distinct len {bv(0,64)}) (= first #x3c) (distinct size {bv(0,64)}))"
    return query(m,[f"(= {m.read('%eax',32)} (ite {gate} id #x00000000))",
                    f"(= {m.read('%rdx',64)} (ite {gate} size {bv(0,64)}))"])


def check(code):
    fill,added,matches = [code(s) for s in ("15added_positions4fill","11fixed_added8added_at","11fixed_added7matches")]
    f,a = min(fill),min(added)
    block(fill,f+0xb,"mov %rcx,%r14\nmov %rdx,%rbp\nmov %rsi,%rbx\nmov %rdi,%r12\nadd $0x8,%r14\nxor %r13d,%r13d\nmov %rdx,%r15")
    block(fill,f+0x62,f"call {a:x}")
    block(added,a+0x45,"mov $0x25074,%ebp\nmovzbl 0x12(%rsp),%eax\nmov %al,0x7(%rsp)")
    block(added,a+0x5a,f"xor %r13d,%r13d\njmp {a+0x99:x}")
    block(added,a+0x99,f"""mov (%r15,%rbp,4),%edx
mov 0x4(%r15,%rbp,4),%r12d
cmp %edx,%r12d
setb %al
cmp $0xee5b6,%r12d
setae %cl
or %al,%cl
je {a+0x60:x}""")
    # check_added_kernels authenticates these offsets and their literal blob
    # against the executable. Every enrolled row reaches the matcher.
    model = Path(__file__).resolve().parents[2]/"models/tokenizer"
    offsets = struct.unpack("<27I",(model/"offsets.bin").read_bytes()[-108:])
    assert all(0 < hi-lo <= 261 and hi < 0xee5b6 for lo,hi in zip(offsets,offsets[1:]))
    block(added,a+0x60,"sub %edx,%r12d")
    block(added,a+0x6a,f"add %rax,%rdx\nlea 0x12(%rsp),%rdi\nmov %r14,%rsi\nmov %r12,%rcx\ncall {min(matches):x}")
    block(added,a+0x97,f"jbe {a+0xbd:x}")
    solver=solver_path()
    for proof,body,off,original,changed in (
            (fill_row,fill,0x3b,"cmpb $0x3c,(%r12,%r13,1)","cmpb $0x3d,(%r12,%r13,1)"),
            (selection,added,0x82,"cmovne %r12,%r13","cmove %r12,%r13"),
            (result,added,0xf2,"and %dl,%cl","or %dl,%cl")):
        solve(solver,proof(body),["sat","unsat"])
        pc=min(body)+off
        block(body,pc,original)
        mutation=body.copy()
        mutation[pc]=body[pc][0],changed
        solve(solver,proof(mutation),["sat","sat"])
