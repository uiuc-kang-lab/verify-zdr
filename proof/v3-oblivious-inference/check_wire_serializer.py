"""Replay the canonical client's request writes on symbolic tokenizer words."""
import re

from check_wipe import block


def serialize(body, success):
    base = min(body)
    # Byte lanes are in x86 memory order. A symbolic lane denotes an
    # arbitrary byte and retains its identity across every load and store.
    used = [("used", i) for i in range(4)]
    ids = [("id", j, i) for j in range(261) for i in range(4)]
    wire = [None] * 1052
    pc = base + 0x73
    end = base + 0xd4
    cursor = None
    equal = None
    edx = ecx = None

    def offset(arg, reg):
        m = re.fullmatch(rf"(-?0x[0-9a-f]+)?\(%{reg}(,%rcx,4)?\)", arg)
        if not m:
            raise ValueError(f"unexpected wire address {arg}")
        return int(m[1] or "0",16) + (4*cursor if m[2] else 0)

    def store(arg, data):
        i = offset(arg,"rbx")
        if not 0 <= i <= len(wire)-len(data) or any(x is not None for x in wire[i:i+len(data)]):
            raise ValueError("overlapping or out-of-range wire write")
        wire[i:i+len(data)] = data

    for _ in range(2048):
        if pc == end:
            break
        pc, asm = body[pc]
        op, args = asm.split(" ",1)
        if "nop" in asm:
            continue
        if asm == "xor %edx,%edx":
            edx = [0]*4
        elif asm == "movzbl 0x8(%rsp),%eax":
            tag = 0 if success else 1
        elif asm == "test %al,%al":
            equal = tag == 0
        elif op in ("je","jne","jmp"):
            if op == "jmp" or (op == "je") == equal:
                pc = int(args,16)
        elif asm == "mov 0x10(%rsp),%edx":
            edx = used.copy()
        elif op == "movl":
            value, addr = args.split(",",1)
            store(addr,int(value[1:],0).to_bytes(4,"little"))
        elif asm == "mov %edx,%ecx":
            ecx = edx.copy()
        elif op == "shr":
            shift, dst = args.split(",")
            n = int(shift[1:],0)
            assert dst == "%ecx" and n in (8,16,24)
            ecx = ecx[n//8:] + [0]*(n//8)
        elif args.startswith(("%cl,","%dh,","%dl,")) and op == "mov":
            reg, addr = args.split(",",1)
            store(addr,[ecx[0] if reg == "%cl" else edx[int(reg == "%dh")]])
        elif op == "mov" and args.startswith("$") and args.endswith(",%ecx"):
            cursor = int(args.split(",")[0][1:],0)
        elif op == "mov" and args.endswith(",%edx"):
            i = offset(args.rsplit(",",1)[0],"r14")
            if not 0 <= i <= len(ids)-4:
                raise ValueError("out-of-range tokenizer word")
            edx = ids[i:i+4]
        elif asm == "bswap %edx":
            edx.reverse()
        elif op == "mov" and args.startswith("%edx,"):
            store(args[5:],edx)
        elif op in ("add","cmp"):
            value, reg = args.split(",")
            assert reg == "%rcx"
            n = int(value[1:],0)
            if op == "add":
                cursor += n
            else:
                equal = cursor == n
        else:
            raise ValueError(f"unmodeled wire instruction {asm}")
    else:
        raise ValueError("wire serializer did not finish")

    expected = list(b"V3Q1") + (used[::-1] if success else [0]*4)
    expected.extend(("id", j, i) for j in range(261) for i in (3,2,1,0))
    if wire != expected:
        raise ValueError("different serialized wire bytes")


def check(body):
    for success in (False,True):
        serialize(body,success)
    # Same span and number of writes. Both values and slot order matter.
    base = min(body)
    for off, old, new in (
        (0x98,"mov %dh,0x6(%rbx)","mov %dl,0x6(%rbx)"),
        (0xc3,"mov -0x4(%r14,%rcx,4),%edx","mov -0x8(%r14,%rcx,4),%edx"),
    ):
        pc = base + off
        block(body,pc,old)
        changed = body.copy()
        changed[pc] = body[pc][0],new
        try:
            serialize(changed,True)
        except ValueError as error:
            if str(error) != "different serialized wire bytes":
                raise
        else:
            raise AssertionError("accepted incorrect wire value")


def slot_step(image, body):
    """One four-slot SIMD iteration, with arbitrary incoming lane sums."""
    from check_token import Lift, bv

    def lane(value, i, width):
        return f"((_ extract {(i+1)*width-1} {i*width}) {value})"

    def vector(words):
        result = words[0]
        for word in words[1:]:
            result = f"(concat {word} {result})"
        return result

    m = Lift()
    base = min(body)
    regs = {}
    for offset, reg in ((9,"%xmm1"),(0x11,"%xmm2"),(0x19,"%xmm4")):
        nxt, op = body[base+offset]
        disp, target = re.fullmatch(r"movdqa (-?0x[0-9a-f]+)\(%rip\),(%xmm\d+)",op).groups()
        assert target == reg
        data = image.data(".rodata",nxt+int(disp,16),16)
        regs[reg] = bv(int.from_bytes(data,"little"),128)

    groups = [m.var(f"g{i}",32) for i in range(4)]
    tokens = [m.var(f"id{i}",32) for i in range(4)]
    inputs = [vector([groups[i], tokens[i], groups[i+1], tokens[i+1]]) for i in (0,2)]
    sums = [m.var(f"sum{i}") for i in range(4)]
    regs["%xmm3"], regs["%xmm0"] = vector(sums[:2]), vector(sums[2:])
    block(body,base+0x30,"movdqu -0x10(%rdi,%rax,8),%xmm5\nmovdqu (%rdi,%rax,8),%xmm6")
    regs["%xmm5"], regs["%xmm6"] = inputs

    def run(pc,end):
        while pc < end:
            pc, asm = body[pc]
            op, args = asm.split()
            operands = args.split(",")
            dst = operands[-1]
            src = regs[operands[-2]]
            if op == "pshufd":
                selector = int(operands[0][1:],16)
                value = vector([lane(src,(selector >> (2*i)) & 3,32) for i in range(4)])
            elif op == "movdqa":
                value = src
            elif op in ("pxor","pand"):
                operation = "bvxor" if op == "pxor" else "bvand"
                value = f"({operation} {regs[dst]} {src})"
            elif op == "pcmpgtd":
                value = vector([f"(ite (bvsgt {lane(regs[dst],i,32)} {lane(src,i,32)}) #xffffffff #x00000000)"
                                for i in range(4)])
            elif op == "paddq":
                value = vector([f"(bvadd {lane(regs[dst],i,64)} {lane(src,i,64)})" for i in range(2)])
            elif op == "punpcklqdq":
                value = vector([lane(regs[dst],0,64),lane(src,0,64)])
            else:
                raise ValueError(f"unexpected slot instruction {asm}")
            name = f"vec{len(m.lines)}"
            m.lines.append(f"(define-fun {name} () (_ BitVec 128) {value})")
            regs[dst] = name
        assert pc == end

    run(base+0x3b,base+0x82)
    m.checks.append(f"(= {regs['%xmm5']} {vector(tokens)})")
    for i,reg in enumerate(("%xmm3","%xmm3","%xmm0","%xmm0")):
        inc = f"(ite (bvult {groups[i]} {bv(261,32)}) {bv(1,64)} {bv(0,64)})"
        m.checks.append(f"(= {lane(regs[reg],i%2,64)} (bvadd {sums[i]} {inc}))")
    # Prove the horizontal sum independently of the loop invariant.
    regs["%xmm3"], regs["%xmm0"] = vector(sums[:2]), vector(sums[2:])
    run(base+0x94,base+0xa1)
    total = f"(bvadd (bvadd {sums[0]} {sums[1]}) (bvadd {sums[2]} {sums[3]}))"
    m.checks.append(f"(= {lane(regs['%xmm1'],0,64)} {total})")
    return "\n".join(m.lines+["(check-sat)",f"(assert (not (and {' '.join(m.checks)})))","(check-sat)"])


def check_slots(image, body):
    from check_client_reply import solve
    from check_pack_bounds import solver_path
    base = min(body)
    block(body,base,"pxor %xmm0,%xmm0\nmov $0x2,%eax")
    block(body,base+0x21,"pxor %xmm3,%xmm3")
    block(body,base+0x82,f"""movdqu %xmm5,-0x8(%rsi,%rax,4)
add $0x4,%rax
cmp $0x106,%rax
jne {base+0x30:x}""")
    # Slot 260 contributes its token and the unsigned comparison carry.
    block(body,base+0xa1,"""movq %xmm1,%rax
mov 0x824(%rdi),%ecx
cmpl $0x105,0x820(%rdi)
adc $0x0,%rax
mov %ecx,0x410(%rsi)
ret""")
    solver = solver_path()
    solve(solver,slot_step(image,body),["sat","unsat"])
    for off, old, new in ((0x74,"pshufd $0xed,%xmm5,%xmm5","pshufd $0xe8,%xmm5,%xmm5"),
                          (0x4f,"pcmpgtd %xmm7,%xmm9","pcmpgtd %xmm9,%xmm7")):
        block(body,base+off,old)
        changed = body.copy()
        changed[base+off] = body[base+off][0],new
        solve(solver,slot_step(image,changed),["sat","sat"])
