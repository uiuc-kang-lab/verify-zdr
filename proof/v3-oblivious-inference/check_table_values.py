"""Refine the admitted x86 byte scan and recursive merge lookup to bpe_tables.rs."""
from pathlib import Path
import re

from check_bpe_tables_native import check_tables
from check_client_reply import solve
from check_pack_bounds import solver_path
from check_record_address_flow import width
from check_token import Lift, bv, resize
from check_wipe import block


def lift(m, body, begin, end):
    """Straight-line integer operations, including both borrows in the lexicographic test."""
    pc = min(body) + begin
    while pc < min(body) + end:
        nxt, asm = body[pc]
        op, operands = asm.split(maxsplit=1)
        args = re.split(r",(?![^()]*\))", operands)
        src, dst = args[0], args[-1]
        n = 8 * width(next(reg for reg in reversed(args) if reg.startswith("%")))
        if op in ("cmp", "sub", "sbb", "add", "shl", "shr", "xor", "or", "and"):
            a, b = m.read(src, n), m.read(dst, n)
            if op in ("cmp", "sub", "sbb"):
                carry = m.flags[1] if op == "sbb" else "false"
                # Unsigned borrow out of b - a - carry.
                borrow = f"(or (bvult {b} {a}) (and (= {b} {a}) {carry}))"
                x = f"(bvsub (bvsub {b} {a}) (ite {carry} {bv(1,n)} {bv(0,n)}))"
            else:
                operator = {"add":"bvadd", "shl":"bvshl", "shr":"bvlshr",
                            "xor":"bvxor", "or":"bvor", "and":"bvand"}[op]
                x = f"({operator} {b} {a})"
                # Only logical-operation flags are subsequently consumed.
                borrow = "false" if op in ("xor","or","and") else None
            if op != "cmp":
                m.write(dst, x, n)
            m.flags = (f"(= {x} {bv(0,n)})", borrow)
        else:
            m.block(body, pc, nxt)
        pc = nxt
    assert pc == min(body) + end


def query(m, checks):
    return "\n".join(m.lines + ["(check-sat)", f"(assert (not (and {' '.join(checks)})))", "(check-sat)"])


def byte_iteration(body):
    b = min(body)
    block(body,b,"movzbl %dil,%ecx\nshl $0x2,%ecx\nxor %eax,%eax")
    block(body,b+0x10,"lea -0x8(%rsp),%rsi\nxor %edi,%edi\nnopw 0x0(%rax,%rax,1)")
    block(body,b+0x4b,f"jne {b+0x20:x}\nret")
    m = Lift()
    byte = m.var("byte",8)
    index, previous, word = m.var("index"), m.var("previous",32), m.var("word",32)
    m.lines.append(f"(assert (bvult index {bv(256,64)}))")
    m.write("%dil", byte, 8)
    lift(m,body,0,9)
    checks = [f"(= {m.read('%eax',32)} {bv(0,32)})"]
    lift(m,body,0x15,0x17)
    checks.append(f"(= {m.read('%rdi',64)} {bv(0,64)})")
    # Induction hypothesis at row index: eax is the preceding accumulator.
    m.write("%rdx", m.var("base"), 64)
    selector = m.read("%rcx",64)
    m.write("%rdi", f"(bvmul index {bv(4,64)})", 64)
    m.write("%eax", previous, 32)
    m.write("(%rdi,%rdx,1)", word, 32)
    lift(m,body,0x20,0x33)
    checks += [f"(= {m.read('%rdx',64)} base)",
               f"(= {m.read('%rdi',64)} (bvmul index {bv(4,64)}))"]
    lift(m,body,0x33,0x4b)
    checks += [f"(= {m.read('%rcx',64)} {selector})", f"(= {m.read('%rdx',64)} base)",
               f"(= {m.read('%eax',32)} (ite (= index {resize(byte,8,64)}) word previous))",
               f"(= {m.read('%rdi',64)} (bvmul (bvadd index {bv(1,64)}) {bv(4,64)}))",
               f"(= {m.flags[0]} (= index {bv(255,64)}))"]
    return query(m, checks)


def pair_node(body):
    p = min(body)
    block(body,p,"push %rbp\npush %r15\npush %r14\npush %r13\npush %r12\npush %rbx\nsub $0x28,%rsp")
    block(body,p+0x14,f"jne {p+0x22:x}\nmov $0xffffffff,%eax\nxor %edx,%edx\njmp {p+0x10b:x}")
    block(body,p+0x3a,f"jae {p+0x11a:x}")
    for site in (0x71,0x8e):
        block(body,p+site,f"call {p:x}")
    block(body,p+0x10b,"add $0x28,%rsp\npop %rbx\npop %r12\npop %r13\npop %r14\npop %r15\npop %rbp\nret")
    m = Lift()
    for reg, name, n in (("%rdi","table",64),("%esi","left",32),("%edx","right",32),
                         ("%rcx","lo",64),("%r8","hi",64)):
        m.write(reg, m.var(name,n), n)
    m.lines += [f"(assert (and (bvule lo hi) (bvule hi {bv(151387,64)})))",
                f"(define-fun mid () (_ BitVec 64) (bvlshr (bvadd lo hi) {bv(1,64)}))"]
    lift(m,body,0xe,0x14)
    checks = [f"(= {m.flags[0]} (= lo hi))"]
    # The empty branch above sets eax = MAX and edx = 0. On the nonempty
    # path, prove the bounds check and the arguments to both recursive calls.
    lift(m,body,0x22,0x3a)
    nonempty = [m.flags[1], f"(= {m.read('%rax',64)} (bvmul mid {bv(16,64)}))",
                "(and (bvule lo mid) (bvult mid hi))"]
    for start, end, slot, name in ((0x40,0x49,"","a"), (0x49,0x53,"0x4","b"),
                                  (0x53,0x5d,"0x8","rank"), (0x5d,0x65,"0xc","token")):
        nonempty += [f"(= {m.read('%rdi',64)} table)", f"(= {m.read('%rax',64)} (bvmul mid {bv(16,64)}))"]
        m.write(slot+"(%rdi,%rax,1)", m.var(name,32), 32)
        lift(m,body,start,end)
    lift(m,body,0x65,0x71)

    def recursive_call(lo, hi, result):
        for reg,n,want in (("%rdi",64,"table"),("%esi",32,"left"),("%edx",32,"right"),
                           ("%rcx",64,lo),("%r8",64,hi)):
            nonempty.append(f"(= {m.read(reg,n)} {want})")
        for reg in ("%rax","%rcx","%rdx","%rsi","%rdi","%r8","%r9","%r10","%r11"):
            m.write(reg, m.var(result+reg[1:]), 64)
        for reg, field in (("%eax","rank"),("%edx","token")):
            m.write(reg,m.var(result+field,32),32)
        m.flags = None

    recursive_call("lo","mid","lower")
    lift(m,body,0x76,0x8e)
    recursive_call(f"(bvadd mid {bv(1,64)})","hi","upper")
    lift(m,body,0x93,0x10b)
    m.lines += ["(define-fun less () Bool (or (bvult left a) (and (= left a) (bvult right b))))",
                "(define-fun equal () Bool (and (= left a) (= right b)))"]
    for reg, field in (("%eax","rank"),("%edx","token")):
        nonempty.append(f"(= {m.read(reg,32)} (ite equal {field} (ite less lower{field} upper{field})))")
    checks.append(f"(=> (distinct lo hi) (and {' '.join(nonempty)}))")
    return query(m, checks)


def lookup_data(image, instruction, register, filename):
    end, asm = instruction
    match = re.fullmatch(rf"lea (-?0x[0-9a-f]+)\(%rip\),%{register}", asm)
    assert match is not None
    data = (Path(__file__).resolve().parents[2]/"models/tokenizer"/filename).read_bytes()
    assert image.data(".rodata", end+int(match[1],16), len(data)) == data


def check(image, code):
    byte, pair = check_tables(image, code, paired=False)
    # x86 mov of a 32-bit memory operand decodes the same little-endian word
    # as verified_core::word. Bind both load bases to the source tables.
    lookup_data(image,byte[min(byte)+9],"rdx","byte_tokens.bin")
    get = code("19record_piece_merges9PairTable3get")
    first = min(get)
    lookup_data(image,get[first],"rdi","merges.bin")
    block(get,get[first][0],f"mov $0x24f5b,%r8d\nxor %ecx,%ecx\njmp {min(pair):x}")
    for body, proof, offset, original, mutation in (
            (byte,byte_iteration,0x28,"sete %al","setne %al"),
            (pair,pair_node,0x6e,"mov %r14,%r8","mov %r12,%r8"),
            (pair,pair_node,0xbb,"cmp %r10d,%r12d","cmp %r12d,%r10d"),
            (pair,pair_node,0x95,"mov 0x10(%rsp),%eax","mov 0x1c(%rsp),%eax")):
        solve(solver_path(), proof(body), ["sat","unsat"])
        pc = min(body)+offset
        block(body,pc,original)
        changed = body.copy()
        changed[pc] = body[pc][0],mutation
        solve(solver_path(), proof(changed), ["sat","sat"])
