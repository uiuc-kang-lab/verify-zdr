"""Two-run equality analysis of the enrolled record reducer's x86 routines.

A fact means equality in both executions, never a concrete value. Registers
without facts and ordinary memory loads may differ. The only memory facts
are bytes in the current stack frame. The caller supplies disjoint array
regions and stack frames and the usual x86-64 SysV call/return contract.
"""
from collections import deque
import re

from check_bpe_tables_native import indirect_target


def register(operand):
    name = operand.removeprefix("%")
    if name in ("ah","bh","ch","dh"):
        return "r" + name[0] + "x"
    for family, names in (("rax", "rax eax ax al"), ("rbx", "rbx ebx bx bl"),
                          ("rcx", "rcx ecx cx cl"), ("rdx", "rdx edx dx dl"),
                          ("rsi", "rsi esi si sil"), ("rdi", "rdi edi di dil"),
                          ("rbp", "rbp ebp bp bpl"), ("rsp", "rsp esp sp spl")):
        if name in names.split():
            return family
    match = re.fullmatch(r"(r(?:[89]|1[0-5]))[dwb]?", name)
    if match:
        return match[1]
    if name == "rip" or re.fullmatch(r"xmm[0-9]+", name):
        return name
    raise ValueError(f"unclassified register {operand}")


def width(operand):
    if operand.startswith("%xmm"):
        return 16
    name = operand[1:]
    if name.endswith(("l", "b", "h")) or name in ("al","bl","cl","dl"):
        return 1
    if name.startswith("e") or name.endswith("d"):
        return 4
    return 8 if name.startswith("r") and not name.endswith("w") else 2


def audit(image, body, public_args, calls, *, stop=None, stack_args=(), choose=None, forget_stack_at=(), failure_exits=(),
          resolved_calls=None, public_loads=None):
    resolved_calls = resolved_calls or {}
    public_loads = public_loads or {}
    start = min(body)
    last = max(body)+1 if stop is None else start+stop
    states = {}
    queue = deque()

    def enqueue(pc, depth, facts):
        if pc >= last:
            # Bounds-failure blocks explicitly excluded by the enclosing
            # native schedule checks and the verified buffer lengths.
            assert stop is not None and (pc == last or pc-start in failure_exits)
            return
        if pc in states:
            old_depth, old = states[pc]
            assert old_depth == depth
            facts = facts & old
            if facts == old:
                return
        states[pc] = depth, frozenset(facts)
        queue.append(pc)

    enqueue(start, 0, {"rip","rsp", *public_args, *stack_args})
    while queue:
        pc = queue.popleft()
        depth, incoming = states[pc]
        facts = set(incoming)
        nxt, asm = body[pc]
        op, _, args = asm.partition(" ")
        operands = re.split(r",(?![^()]*\))", args) if args else []

        def mark(key, equal):
            if equal:
                facts.add(key)
            else:
                facts.discard(key)

        def address(arg):
            return all(register(reg) in facts for reg in re.findall(r"%[a-z0-9]+",arg))

        def stack_bytes(arg, size):
            match = re.fullmatch(r"(-?0x[0-9a-f]+)?\(%rsp\)",arg)
            if match is None:
                return []
            offset = depth + int(match[1] or "0",16)
            return list(range(offset, offset+size))

        def equal(arg, size):
            if arg.startswith("$"):
                return True
            if arg.startswith("%"):
                return register(arg) in facts or (size == 1 and arg not in ("%ah","%bh","%ch","%dh")
                                                  and ("byte",register(arg)) in facts)
            locations = stack_bytes(arg,size)
            return bool(locations) and all(i in facts for i in locations)

        def write(arg, size, value):
            if arg.startswith("%"):
                reg = register(arg)
                if arg not in ("%ah","%bh","%ch","%dh"):
                    mark(("byte",reg),value and not reg.startswith("xmm"))
                # Only 32-bit and full-width scalar writes erase high bits.
                if size < 4 or reg.startswith("xmm"):
                    value = value and reg in facts
                mark(reg,value)
            else:
                for i in stack_bytes(arg,size):
                    mark(i,value)

        def require(ok, reason):
            if not ok:
                raise ValueError(f"{pc-start:#x} {asm}: {reason}")

        if "nop" in asm or asm == "xchg %ax,%ax":
            pass
        elif op == "ret":
            require(depth == 0, "unbalanced return")
            continue
        elif op in ("push","pop"):
            if op == "push":
                depth -= 8
                for i in range(depth,depth+8):
                    facts.discard(i)
            else:
                write(args,8,False)
                depth += 8
        elif op.startswith("j"):
            dest = int(args,16)
            if op != "jmp":
                flags = {"je":{"zf"}, "jne":{"zf"}, "jae":{"cf"}, "jb":{"cf"}, "ja":{"cf","zf"}, "jbe":{"cf","zf"}}[op]
                require(flags <= facts, "branch condition can differ")
                enqueue(nxt,depth,facts)
            if dest in calls:
                require(op == "jmp" and depth == 0 and calls[dest] <= facts, "unsafe tail call")
            else:
                enqueue(dest,depth,facts)
            continue
        elif op == "call":
            if args.startswith("*"):
                dest = resolved_calls.get(pc,indirect_target(image,body[pc]))
            else:
                dest = int(args,16)
            require(dest in calls and calls[dest] <= facts, "callee requires public addresses or bounds")
            # A callee may use its caller's red zone.
            facts.difference_update(i for i in list(facts) if isinstance(i,int) and i < depth)
            if dest in forget_stack_at:
                facts.difference_update(i for i in list(facts) if isinstance(i,int))
            if dest == choose:
                # choose writes 12 bytes through its first argument. None of
                # these bytes may retain equality facts after the call.
                for i in range(depth+0x10,depth+0x1c):
                    facts.discard(i)
            for reg in "rax rcx rdx rsi rdi r8 r9 r10 r11".split():
                write("%"+reg,8,False)
            facts.difference_update(("cf","zf"))
            facts.difference_update(reg for reg in list(facts) if str(reg).startswith("xmm"))
        else:
            if op != "lea":
                require(all(address(a) for a in operands if "(" in a), "data address can differ")
            src, dst = operands[0], operands[-1]
            if dst.startswith("%"):
                size = width(dst)
            elif src.startswith("%"):
                size = width(src)
            else:
                size = 4 if op == "cmpl" else 8
            if op in ("cmpb","movb") or op.startswith("set"):
                size = 1
            if op in ("movq","movd"):
                size = 8 if op=="movq" else 4

            if op == "lea":
                write(dst,size,address(src))
            elif op == "movb":
                write(dst,1,equal(src,1))
            elif op in ("mov","movabs","movq","movd","movdqa","movdqu","movzbl","movsbl","movzwl","movslq"):
                if pc in public_loads:
                    require(asm == public_loads[pc] and op == "mov" and "(" in src
                            and dst.startswith("%"), "different public table load")
                    write(dst,size,True)
                else:
                    write(dst,size,equal(src,{"movzbl":1,"movsbl":1,"movzwl":2,"movslq":4}.get(op,size)))
            elif op in ("cmp","cmpb","cmpl","cmpq","test"):
                value = equal(src,size) and equal(dst,size)
                mark("zf",value)
                mark("cf",value or op == "test")
            elif op in ("setge","setns","setl"):
                write(dst,size,False)
            elif op in ("seta","setbe"):
                write(dst,size,{"zf","cf"} <= facts)
            elif op in ("sete","setb","setae","setne"):
                write(dst,size,("cf" if op in ("setb","setae") else "zf") in facts)
            elif op in ("cmovb","cmove","cmovne"):
                write(dst,size,("cf" if op=="cmovb" else "zf") in facts and equal(src,size) and equal(dst,size))
            elif op in ("cmovs","cmovns","cmovl","cmovge"):
                # Sign and overflow flags are not tracked.
                write(dst,size,False)
            elif op in ("add","sub","inc","dec","decq","shl","shr","sar","xor","or","and","neg","adc","sbb"):
                value = equal(src,size) and equal(dst,size)
                if op == "xor" and src == dst:
                    value = True
                if op in ("adc","sbb"):
                    value = value and "cf" in facts
                if dst == "%rsp":
                    require(op in ("add","sub") and src.startswith("$"), "dynamic frame")
                    depth += int(src[1:],0) * (1 if op=="add" else -1)
                write(dst,size,value)
                if op in ("shl","shr","sar"):
                    # A zero count preserves the incoming flags. The x86
                    # count mask is 0x3f for 64-bit operands and 0x1f otherwise.
                    count = (int(src[1:],0) & (63 if size == 8 else 31)
                             if src.startswith("$") else 1 if len(operands) == 1 else None)
                    if count != 0:
                        mark("zf",value and (count is not None or "zf" in facts))
                        mark("cf",value and count is not None and count < size*8)
                else:
                    mark("zf",value)
                if op not in ("inc","dec","decq","shl","shr","sar"):
                    mark("cf",value or op in ("xor","or","and"))
            elif op == "bswap":
                require(size in (4,8) and dst.startswith("%"), "invalid byte swap")
                write(dst,size,equal(dst,size))
            elif op == "not":
                write(dst,size,equal(dst,size))
            elif op == "mul":
                require(len(operands) == 1 and src.startswith("%") and size == 8,
                        "unclassified implicit multiply")
                write("%rax",8,False)
                write("%rdx",8,False)
                facts.difference_update(("zf","cf"))
            elif op in ("imul","ror"):
                # These forms in the Hangul arithmetic only produce scalar
                # data. A private result and unknown flags suffice.
                require(len(operands) >= 2 and dst.startswith("%"), "implicit multiply or rotate")
                write(dst,size,False)
                facts.difference_update(("zf","cf"))
            elif op == "movups":
                write(dst,16,False)
            elif op in ("pshuflw","pslldq","psrldq","movsd","movss","movaps","movmskps","pmovmskb","psllw","shufps","andps","orps","pcmpeqd","pcmpeqb","pcmpgtb",
                        "pminub","pslld","punpcklbw","punpcklwd","pxor","punpckldq","punpcklqdq","pshufd","pcmpgtd","pand","pandn","por","paddq"):
                # The vectorized data path can only lose facts.
                write(dst,size,False)
            else:
                raise ValueError(f"unclassified instruction {asm}")
        enqueue(nxt,depth,facts)


def check_flow(image, byte, pair, get, choose, compact, gather, reduce, store, write):
    signatures = {min(code): set(args.split()) for code, args in (
        (byte,""), (pair,"rdi rcx r8"), (get,""), (choose,"rdi rsi"),
        (compact,"rdi"), (gather,"rdi"), (reduce,"rsi rdx"), (write,"rdi rsi"))}
    for code in (byte, pair, get, choose, compact, gather, write):
        audit(image,code,signatures[min(code)],signatures,stop=0x11a if code is pair else None)
    audit(image,store,{"rdi","rsi","r9"},signatures,stop=0xf8,stack_args=range(24,32))
    audit(image,reduce,signatures[min(reduce)],signatures,choose=min(choose))

    # Sensitivity controls change a single decoded instruction inside the
    # otherwise pinned gather, without executing a modified binary.
    original = min(gather)
    for offset, instruction, reason in (
        (0x1d, "mov 0x4(%rdi,%rsi,8),%eax", "data address"),
        (0x36, "cmp $0x106,%rsi", "branch condition"),
    ):
        changed = gather.copy()
        pc = original + offset
        changed[pc] = (changed[pc][0], instruction)
        try:
            audit(image, changed, {"rdi"}, signatures)
        except ValueError as error:
            if reason not in str(error):
                raise
        else:
            raise AssertionError(f"accepted unequal {reason}")
