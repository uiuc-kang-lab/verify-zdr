"""Trace the enrolled model worker from its fixed request copy through the 16 reply stores."""
import hashlib
import re
from pathlib import Path

from check_borrowed_records import wire_routes
from check_bpe_tables_native import indirect_target
from check_cache import instructions
from check_fixed_worker import check_round_loop
from check_client_reply import solve
from check_pack_bounds import solver_path
from check_record_address_flow import audit
from check_table_values import query
from check_token import Lift, bv, resize
from check_wipe import block


def sanitize(body):
    b = min(body)
    m = Lift()
    header, raw_count, raw_token = (m.var(name,32) for name in ("tag","count","token"))
    def network(word):
        return "(concat " + " ".join(f"((_ extract {i+7} {i}) {word})" for i in (0,8,16,24)) + ")"
    count, token = network(raw_count), network(raw_token)
    in_range = f"(and (bvugt {count} {bv(0,32)}) (bvule {count} {bv(261,32)}))"
    m.write("(%rdi)",header,32)
    m.write("0x4(%rdi)",raw_count,32)
    m.block(body,b+0x59,b+0x8e)
    checks = [f"(= {m.read('%rax',64)} {resize(count,32,64)})",
              f"(= {m.read('%r10',64)} {bv(0,64)})"]
    block(body,b+0xb3,"mov $0x1,%bl")
    index, valid = m.var("i"), m.var("valid",1)
    m.lines.append(f"(assert (bvult i {bv(261,64)}))")
    m.write("%r10",index,64)
    m.write("%bl",resize(valid,1,8),8)
    m.write("0x8(%rdi,%r10,4)",raw_token,32)
    m.block(body,b+0xe4,b+0x12f)
    in_vocab = f"(bvult {token} {bv(151936,32)})"
    current = f"(and (= valid #b1) {in_vocab} (or (bvult i {resize(count,32,64)}) (= token {bv(0,32)})))"
    checks += [f"(= {m.read('%r10',64)} (bvadd i {bv(1,64)}))",
               f"(= {m.read('(%rdx,%r10,4)',32)} (ite {in_vocab} {token} {bv(0,32)}))",
               f"(= {m.read('%bl',8)} (ite {current} #x01 #x00))"]
    # The two immediate-to-memory compares have explicit 32-bit width.
    for offset, asm, operand, imm, end in (
            (0x13c,"cmpl $0x105,0x20(%rsp)","0x20(%rsp)",261,0x151),
            (0x151,"cmpl $0x31513356,0x24(%rsp)","0x24(%rsp)",0x31513356,0x160)):
        pc = b+offset
        block(body,pc,asm)
        a,c = m.read(operand,32),bv(imm,32)
        m.flags = (f"(= {a} {c})",f"(bvult {a} {c})")
        m.block(body,body[pc][0],b+end)
    checks += [f"(= {m.read('%rax',64)} (ite {in_range} {resize(count,32,64)} {bv(1,64)}))",
               f"(= {m.read('%dl',8)} (ite (and (= tag #x31513356) {in_range} {current}) #x01 #x00))"]
    return query(m,checks)


def response_bytes(body):
    # wire_routes discharges all bounds checks for the caller's public size.
    m = Lift()
    accepted, valid = m.var("accepted",1), m.var("valid",1)
    m.write("%sil",resize(accepted,1,8),8)
    m.write("0xc(%rdi)",resize(valid,1,8),8)
    fields = ("count","first","second")
    for arg, name in zip(("0x8(%rdi)","(%rdi)","0x4(%rdi)"), fields):
        m.write(arg,m.var(name,32),32)
    for pc, (end,asm) in body.items():
        op, _, operands = asm.partition(" ")
        if op == "ret":
            break
        if op in ("push","pop","sub","add","cmp","test","je","jbe","jb"):
            continue
        if op == "movb":
            imm, dest = operands.split(",")
            m.write(dest,m.read(imm,8),8)
        elif op == "shr":
            imm, reg = operands.split(",")
            m.write(reg,f"(bvlshr {m.read(reg,32)} {m.read(imm,32)})",32)
        elif operands.startswith("%bh,"):
            m.write(operands.split(",")[1],f"((_ extract 15 8) {m.read('%ebx',32)})",8)
        else:
            m.block(body,pc,end)
    expected = [bv(x,8) for x in b"V3A1"]
    for field in fields:
        for shift in (24,16,8,0):
            byte = f"((_ extract {shift+7} {shift}) {field})"
            expected.append(f"(ite (= (bvand accepted valid) #b1) {byte} #x00)")
    checks = []
    for i, byte in enumerate(expected):
        slot = (f"{i:#x}" if i else "") + "(%rdx)"
        checks.append(f"(= {m.read(slot,8)} {byte})")
    return query(m,checks)


def worker(image, codec_counts):
    from check_exchange_worker_count import check as check_worker_count
    name, = (n for n in image.names.values() if "28___rust_begin_short_backtraceNCNCINv" in n
             and "16supervised_model8exchange" in n)
    code = instructions(image.path,name,"t")
    b = min(code)
    def callee(offset,suffix):
        pc = b+offset
        target = image.names[indirect_target(image,code[pc])]
        assert target.endswith(suffix), target
        return code[pc][0]
    block(code,b+0x7c,"lea 0x469(%rsp),%rsi\nlea 0x4c(%rsp),%rdi\nmov $0x41c,%edx")
    init = callee(0x8e,"memcpy")
    nxt, call = code[init]
    assert image.names[int(call.split()[1],16)].endswith("14fp_environment9establish")
    block(code,nxt,f"test %al,%al\nje {b+0x244:x}")
    block(code,b+0xa1,"""mov %r12,0x20(%rsp)
mov %r14,0x40(%rsp)
xorps %xmm0,%xmm0
movaps %xmm0,(%rsp)
mov 0x10(%r15),%r12
mov 0x11068(%r12),%rax
mov %rax,0x38(%rsp)
mov 0x11070(%r12),%r13
lea 0x468(%rsp),%rbp""")
    nxt, op = code[b+0xd3]
    disp, = re.fullmatch(r"lea (-?0x[0-9a-f]+)\(%rip\),%r14",op).groups()
    assert image.names[nxt+int(disp,16)] == "memset"
    block(code,nxt,"""mov $0x414,%edx
mov %rbp,%rdi
xor %esi,%esi
call *%r14
lea 0x4c(%rsp),%rdi
mov $0x41c,%esi
mov %rbp,%rdx""")
    block(code,callee(0xf4,"7v3_wire14decode_request"),"""mov %dl,0x1f(%rsp)
lea 0x28(%rsp),%rdi
mov %r12,%rsi
mov %rbp,%rdx
mov %rax,%rcx
mov 0x38(%rsp),%r8
mov %r13,%r9""")
    block(code,callee(0x114,"9v3_decode8generate"),"""mov $0x414,%edx
mov %rbp,%rdi
xor %esi,%esi
call *%r14
mov 0x11078(%r12),%rdi""")
    block(code,callee(0x12f,"12PollDeadline9cancelled"),"""xor $0x1,%al
and 0x1f(%rsp),%al
movzbl %al,%esi
mov %rsp,%rdx
mov $0x10,%ecx
lea 0x28(%rsp),%rdi""")
    stores = ["mov 0x18(%r15),%r14","mov 0x20(%r15),%rsi"]
    for i in range(16):
        offset = f"{i:#x}" if i else ""
        stores.extend((f"movzbl {offset}(%rsp),%eax",f"mov %al,{offset}(%r14)"))
    end = block(code,callee(0x14b,"7v3_wire12encode_reply"),"\n".join(stores))
    assert block(code,end,"lea 0x28(%rsp),%rdi") == b+0x1ec
    callee(0x1ec,"12PollDeadline15before_response")

    from check_ready_array_receive import check as check_ready_array_receive
    check_ready_array_receive(image,code)
    check_worker_count(image,code,codec_counts)
    from check_service_installation import validate
    validate(code,codec_counts)


def codec_flow(image, body, public_args):
    b = min(body)
    ret = min(pc for pc,(_,op) in body.items() if op == "ret")
    limit = body[ret][0]
    # wire_routes has independently discharged the out-of-bounds exits.
    exits = {int(op.split()[1],16)-b for pc,(_,op) in body.items()
             if pc < ret and op.startswith("j") and int(op.split()[1],16) >= limit}
    audit(image,body,public_args,{},stop=limit-b,failure_exits=exits)


def generator_wipes(image, code):
    """Bind the five normal caller-external resets to the previously audited musl memset."""
    from check_stack_wipe import MEMSET

    b = min(code)
    for off in (0x39,0x60,0x28b):
        if image.names[indirect_target(image,code[b+off])] != "memset":
            raise ValueError("different generator reset target")
    for off in (0x2f,0x281):
        block(code,b+off,"mov 0x40(%rbx),%rdi\nshl $0x2,%rdx\nxor %esi,%esi")
    block(code,b+0x56,"mov $0x11000,%edx\nmov %r12,%rdi\nxor %esi,%esi")
    pc = b+0x2a8
    end, asm = code[pc]
    disp, = re.fullmatch(r"lea (-?0x[0-9a-f]+)\(%rip\),%rbx",asm).groups()
    if image.names[end+int(disp,16)] != "memset":
        raise ValueError("different cleanup reset target")
    block(code,end,"""mov $0x11000,%edx
mov 0x38(%rsp),%rdi
xor %esi,%esi
call *%rbx
shl $0x2,%r15
mov %r14,%rdi
xor %esi,%esi
mov %r15,%rdx
call *%rbx""")
    if hashlib.sha256(image.primitive("memset",196)).hexdigest() != MEMSET:
        raise ValueError("different audited reset implementation")


def generator_caller_count(image, code):
    """Ordinary generate entry through ret at the enrolled nonempty cache/vocabulary shape."""
    from check_rounds import RoundLayout, round_flow

    b = min(code)
    check_round_loop(image, code)
    step = b + 0x180
    layout = RoundLayout(b+0x10f, b+0xb0, b+0x26d, step, code[step][1].split()[1], "rbp")
    round_flow(code, layout)
    generator_wipes(image, code)
    from check_generate_resets import check as reset_cost
    assert reset_cost(image,code) == 86

    # Entry and cleanup test the same public cache extent. The empty-logits
    # error path is unreachable with the enrolled 151936-word logits buffer.
    block(code, b+0x26, f"mov 0x48(%rsi),%rdx\ntest %rdx,%rdx\nje {b+0x3f:x}")
    block(code, b+0x66, f"test %r15,%r15\nje {b+0x369:x}")
    block(code, b+0x278, f"mov 0x48(%rbx),%rdx\ntest %rdx,%rdx\nje {b+0x291:x}")
    branches = [pc-b for pc, (_, op) in sorted(code.items())
                if pc < b+0x369 and op.startswith(("j", "ret"))]
    if branches != [0x2d,0x69,0x9f,0x109,0x11d,0x1b6,0x262,0x268,0x27f,0x368]:
        raise ValueError("different generator caller control flow")

    # Caller instructions include call and return sites. Callee bodies are
    # accounted separately. The last round bypasses the two prompt loads.
    rounds, vocabulary = 262, 151936
    phases = (("ENTRY",0,0xa1,1), ("UPDATE",0xb0,0x10f,rounds),
              ("SELECT",0x10f,0x11f,rounds), ("PROMPT_LOADS",0x11f,0x127,rounds-1),
              ("STEP_CALL",0x127,0x186,rounds), ("SCAN_SETUP",0x186,0x1e0,rounds),
              ("LOGIT",0x1e0,0x268,rounds*(vocabulary-1)), ("BACK",0x268,0x26d,rounds),
              ("EXIT",0x26d,0x369,1))
    measured = {"ROUNDS":rounds, "PROMPT_ROUNDS":rounds-1, "SCAN_VISITS":vocabulary-1}
    count = 0
    for name,start,stop,times in phases:
        length = sum(b+start <= pc < b+stop for pc in code)
        measured[name] = length
        count += length*times
    measured["COMPLETE"] = count
    proof = Path(__file__).with_name("generate_instruction_count.rs").read_text()
    declared = {key:int(value) for key,value in re.findall(
        r"^pub const (\w+)\s*:\s*u64\s*=\s*([0-9]+)\s*;",proof,re.M)}
    if any(declared.get(key) != value for key,value in measured.items()):
        raise ValueError(f"generator count proof differs from compiled phase sizes {measured}")
    return count


def check(image):
    from check_chacha_count import check as check_chacha_count
    from check_exchange_fp import check as check_fp
    from check_enrolled_step_helpers import check_current
    check_current(image,solver_path())
    check_chacha_count(image)
    check_fp(image)
    codec_counts = wire_routes(image.path)
    assert codec_counts == (8418,80)
    worker(image,codec_counts)
    generate = instructions(image.path,"9v3_decode8generate","T")
    generator_caller_count(image,generate)
    body = instructions(image.path,"7v3_wire14decode_request","T")
    codec_flow(image,body,{"rdi","rsi","rdx"})
    pc = min(body)+0xe4
    changed = body.copy()
    changed[pc] = body[pc][0],"mov 0x8(%rdi,%rax,4),%r11d"
    try:
        codec_flow(image,changed,{"rdi","rsi","rdx"})
    except ValueError as error:
        assert "data address can differ" in str(error)
    else:
        raise ValueError("accepted a request read indexed by the private token count")
    solve(solver_path(),sanitize(body),["sat","unsat"])
    pc = min(body)+0x11f
    block(body,pc,"or %bpl,%r11b")
    changed = body.copy()
    changed[pc] = body[pc][0],"and %bpl,%r11b"
    solve(solver_path(),sanitize(changed),["sat","sat"])
    response = instructions(image.path,"7v3_wire12encode_reply","T")
    codec_flow(image,response,{"rdi","rdx","rcx"})
    solve(solver_path(),response_bytes(response),["sat","unsat"])
    pc = min(response)+0xe
    block(response,pc,"and 0xc(%rdi),%sil")
    changed = response.copy()
    changed[pc] = response[pc][0],"or 0xc(%rdi),%sil"
    solve(solver_path(),response_bytes(changed),["sat","sat"])
