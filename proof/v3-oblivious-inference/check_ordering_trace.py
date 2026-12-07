"""Replay the ordering caller with an opaque formatted length and scalar data."""
import re

from check_emission_trace import Address, Memory
from check_record_address_flow import register, width
from check_tokenizer_memory_calls import resolver_slots
from check_wipe import block


def check(image, body, pack, scan, lookup, insert, *, admitted=False):
    base = min(body)
    result, template, chars, stack = map(Address, ("result", "template", "chars", "stack"))
    locals_size = 0x11b8 if admitted else 0x11d8
    frame = locals_size + 6*8
    if admitted:
        regs = dict(rdi=template, rsi="formatted length", rdx=chars, rcx=261)
    else:
        regs = dict(rdi=result, rsi=template, rdx="formatted length", rcx=chars, r8=261)
    regs["rsp"] = stack.plus(frame)
    saved = ("rbp", "rbx", "r12", "r13", "r14", "r15")
    regs.update({r: "incoming "+r for r in saved})
    memory = Memory()
    memory.store(stack.plus(frame), 8, "return")
    batch = stack.plus(locals_size - 3192)
    ordered = batch.plus(-1320)
    ordered_bytes = tuple(ordered.plus(i) for i in range(1320))
    calls = []
    slots = resolver_slots(image)
    cf = zf = None
    fills = iter(((batch,3192),(ordered,1320),(ordered,1320),(batch,3192)))
    copied = []
    row_reads = []

    def arguments(*expected):
        assert [regs.get(r) for r in ("rdi","rsi","rdx")[:len(expected)]] == list(expected)

    def address(arg):
        match = re.fullmatch(r"(-?0x[0-9a-f]+)?\((%\w+)(?:,(%\w+),([148]))?\)", arg)
        assert match, arg
        off = int(match[1] or "0", 16)
        if match[2] == "%rip":
            return Address("image", nxt+off)
        ptr = regs.get(register(match[2]))
        assert isinstance(ptr, Address), (asm, ptr)
        if match[3]:
            index = regs.get(register(match[3]))
            assert isinstance(index, int), (asm, index)
            off += index * int(match[4])
        return ptr.plus(off)

    def bounded(ptr, n):
        assert (ptr.region in ("stack","chars","result") and 0 <= ptr.offset
                and ptr.offset+n <= {"stack":frame+8, "chars":1044, "result":16}[ptr.region])

    def read(arg, n):
        if arg.startswith("$"):
            return int(arg[1:], 0) % (1 << (8*n))
        if arg.startswith("%"):
            value = regs.get(register(arg))
            if isinstance(value, int):
                return value % (1 << (8*n))
            return value if n == 8 else None
        ptr = address(arg)
        if ptr.region == "image":
            assert n == 8 and slots[ptr.offset] == "memset_ifunc"
            return slots[ptr.offset]
        bounded(ptr, n)
        if ptr.region == "stack" and batch.offset <= ptr.offset < batch.offset + 3192:
            assert n == 4
            row_reads.append(ptr.offset - batch.offset)
        return memory.load(ptr, n)

    def write(arg, n, value):
        if isinstance(value, int):
            value %= 1 << (8*n)
        if arg.startswith("%"):
            reg = register(arg)
            if n < 4:
                prior = regs.get(reg)
                mask = (1 << (8*n)) - 1
                value = (prior & ~mask) | value if isinstance(prior,int) and isinstance(value,int) else None
            regs[reg] = value
        else:
            ptr = address(arg)
            bounded(ptr, n)
            if ptr.region == "chars":
                assert n == 4
                copied.append(ptr.offset)
            memory.store(ptr, n, value)

    pc = base
    for count in range(1, 16186):
        nxt, asm = body[pc]
        op, _, args = asm.partition(" ")
        operands = re.split(r",(?![^()]*\))",args)
        src, dst = operands[0], operands[-1]
        if "nop" in asm:
            pass
        elif op == "push":
            regs["rsp"] = regs["rsp"].plus(-8)
            memory.store(regs["rsp"],8,read(src,8))
        elif op == "pop":
            write(dst,8,memory.load(regs["rsp"],8))
            regs["rsp"] = regs["rsp"].plus(8)
        elif op == "ret":
            assert regs["rsp"] == stack.plus(frame)
            memory.expect(regs["rsp"],8,"return")
            assert all(regs[r] == "incoming "+r for r in saved)
            assert copied == list(range(0,165*4,4))
            assert row_reads == [24*i+j for i in range(133) for j in (4,0,8,12,16,20)]
            if not admitted:
                memory.expect(result,1,0)
            memory.expect(batch,3192,0)
            # black_box borrows the wiped batch by spilling its pointer into
            # the now-dead first ordered slot, after that allocation's wipe.
            memory.expect(ordered,8,batch)
            memory.expect(ordered.plus(8),1312,0)
            assert calls == ["fill",pack,scan,"fill"] + [lookup,insert]*532 + ["fill","fill"]
            return count
        elif op == "lea":
            write(dst,8,address(src))
        elif op in ("mov","movq","movb","movzbl"):
            if op == "mov":
                n = width(dst if dst.startswith("%") else src)
            else:
                n = {"movq":8,"movb":1,"movzbl":1}[op]
            write(dst,4 if op == "movzbl" else n,read(src,n))
        elif op == "call":
            target = read(args[1:],8) if args.startswith("*") else int(args,16)
            if target == "memset_ifunc":
                dest = regs["rdi"]
                expected = next(fills)
                arguments(expected[0],0,expected[1])
                bounded(dest,expected[1])
                memory.store(dest,expected[1],0)
                target = "fill"
            elif target == pack:
                arguments(template,"formatted length",batch)
                memory.expect(batch,3192,0)
                memory.store(batch,3192,None)
            elif target == scan:
                arguments(batch)
                memory.store(batch,3192,None)
            elif target == lookup:
                assert regs.get("rsi") == 0 and regs.get("rdx") == 810
            elif target == insert:
                arguments(ordered)
                # Each call may replace every row. Forget any live facts
                # about these bytes, including facts from intervening stores.
                for ptr in ordered_bytes:
                    memory.data.pop(ptr, None)
            else:
                raise ValueError(f"unclassified ordering call {asm}")
            calls.append(target)
            assert regs["rsp"] == stack
            for r in ("rax","rcx","rdx","rdi","rsi","r8","r9","r10","r11"):
                regs.pop(r,None)
            cf = zf = None
        elif op in ("cmp","cmpl","test"):
            n = 4 if op == "cmpl" else width(dst)
            a,b = read(dst,n),read(src,n)
            if isinstance(a,int) and isinstance(b,int):
                cf,zf = (a<b,a==b) if op!="test" else (False,(a&b)==0)
            else:
                cf,zf = (False,None) if op=="test" else (None,None)
        elif op.startswith("set"):
            value = {"setb":cf,"setae":None if cf is None else not cf,
                     "setne":None if zf is None else not zf,
                     "seta":None if cf is None or zf is None else not (cf or zf)}[op]
            write(dst,1,value)
        elif op == "cmovb":
            assert cf is not None
            if cf:
                write(dst,8,read(src,8))
        elif op in ("add","sub","inc","shl","xor","and","or","sbb"):
            n = width(dst)
            a,b = read(dst,n),read(src,n)
            value = None
            if isinstance(a,Address):
                assert op in ("add","sub") and dst=="%rsp" and isinstance(b,int)
                value = a.plus(b if op=="add" else -b)
            elif op=="xor" and src==dst:
                value = 0
            elif isinstance(a,int) and isinstance(b,int):
                if op=="sbb":
                    value = None if cf is None else a-b-int(cf)
                else:
                    value = {"add":lambda:a+b,"sub":lambda:a-b,"inc":lambda:a+1,
                             "shl":lambda:a<<(b%64),"xor":lambda:a^b,
                             "and":lambda:a&b,"or":lambda:a|b}[op]()
            write(dst,n,value)
            # Only CMP and TEST flags are consumed along this caller path.
            cf = zf = None
        elif op in ("je","jne","jmp"):
            if not admitted and pc==base+0x297:
                # The verified canonical formatted record fits the ordered
                # capacity. This is the sole source-level success summary.
                block(body,base+0x28a,"cmp %r8,%rbp\nseta %al\nor %al,%r13b\ntest $0x1,%r13b")
                assert asm == f"je {base+0x2a6:x}"
                nxt = int(args,16)
            elif op == "jmp":
                nxt = int(args,16)
            else:
                assert zf is not None, (pc-base,asm)
                if zf == (op=="je"):
                    nxt = int(args,16)
        else:
            raise ValueError(f"unclassified ordering instruction {asm}")
        pc = nxt
    raise ValueError("ordering trace exceeded the canonical instruction bound")


def check_controls(image, body, pack, scan, lookup, insert):
    # Keep counts and branch instructions unchanged. Both a secret-indexed
    # read and the wrong public insertion buffer must invalidate the replay.
    base = min(body)
    for offset, before, after in (
        (0xfa, "mov 0x558(%rsp,%rax,1),%r14d", "mov 0x558(%rsp,%rbx,1),%r14d"),
        (0xda, "lea 0x38(%rsp),%rdi", "lea 0x560(%rsp),%rdi"),
    ):
        pc = base + offset
        block(body, pc, before)
        changed = body.copy()
        changed[pc] = body[pc][0], after
        try:
            check(image, changed, pack, scan, lookup, insert)
        except AssertionError:
            continue
        raise ValueError("accepted modified ordering address")
