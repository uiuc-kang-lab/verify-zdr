"""Two-run control and address checks for the pinned glibc byte routines."""
from collections import deque
import re

from check_cache import instructions
from check_record_address_flow import register, width
from check_sqrt import output
from check_wipe import block


def symbol_map(path):
    return {int(a,16): name for a,name in re.findall(
        r"^([0-9a-f]+) [bBdDrR] (\S+)$",output("nm","-n",path),re.M)}


def implementations(image, resolver, globals_):
    # Resolver code reads only the loader's public feature record. At every
    # return RAX must contain one of the linked function addresses. A join
    # loses a register fact if any predecessor did not establish it.
    code = instructions(image.path, " "+resolver, "t")
    entry = min(code)
    features, = (addr for addr,n in globals_.items() if n == "_dl_x86_cpu_features")
    entries = set()
    states = {}
    # Bare names are initialized registers. Starred names additionally carry
    # an implementation address; single-byte CH and DH alias RCX and RDX.
    def reg(operand):
        return register({"%ch":"%ecx", "%dh":"%edx"}.get(operand, operand))

    todo = [(entry, frozenset())]
    while todo:
        pc, facts = todo.pop()
        if pc in states:
            facts &= states[pc]
            if facts == states[pc]:
                continue
        states[pc] = facts
        nxt, asm = code[pc]
        op, _, args = asm.partition(" ")
        if op == "ret":
            assert "*rax" in facts
            continue
        if op.startswith("j"):
            assert op in {"jne","je","js","jns"} and "flags" in facts
            todo.append((int(args,16),facts))
        elif "nop" in asm:
            pass
        elif op == "lea":
            match = re.fullmatch(r"(-?0x[0-9a-f]+)\(%rip\),%(rax|rdx)",args)
            assert match
            dest = nxt+int(match[1],16)
            assert dest in image.names
            entries.add(dest)
            facts |= {match[2], "*"+match[2]}
        elif op.startswith("cmov"):
            assert op in ("cmove","cmovne") and args == "%rdx,%rax" and {"*rax","*rdx","flags"} <= facts
        else:
            assert op in {"mov","test","testb","and","not"}, asm
            if "(" in args:
                disp, = re.findall(r"(-?0x[0-9a-f]+)\(%rip\)",args)
                assert features <= nxt+int(disp,16) <= features+0x210-4
            operands = args.split(",")
            for arg in (operands[:-1] if op=="mov" else operands):
                if arg.startswith("%"):
                    assert reg(arg) in facts
                else:
                    assert arg.startswith("$") or "(%rip)" in arg
            if op in ("test","testb","and"):
                facts |= {"flags"}
            if op not in {"test","testb"}:
                dst = operands[-1]
                dest = reg(dst)
                if dst.endswith(("h","l","w","b")):
                    assert dest in facts
                facts = (facts - {"*"+dest}) | {dest}
        todo.append((nxt,facts))
    return entries


def alignment_jumps(code, entry):
    # glibc uses three code tables indexed by the low four bits of the
    # source/destination displacement. Both forward paths inherit the mask
    # at +0x9d. The backwards path masks the displacement at +0x104.
    b = entry
    direct_entries = [(pc-b,int(op.split()[1],16)-b) for pc,(_,op) in code.items()
                      if op.startswith("j") and "*" not in op and b+0x80<=int(op.split()[1],16)<b+0x140]
    assert direct_entries == [(0x15,0x80),(0x8f,0xd6),(0xb7,0x110),(0x122,0xb9)]
    # Check every write to either index or target base between its defining
    # instruction and the indirect jump, including the non-temporal detour.
    for lo, hi, watched, writes in (
            (0x9d,0xd4,("rcx",),[0x9d,0xce,0xd1]),
            (0xc7,0xd4,("r9",),[0xc7]),
            (0xfd,0x10d,("rcx","r9"),[0xfd,0x104,0x107,0x10a]),
            (0x110,0x13e,("rcx","r8","rdx"),[0x124,0x127,0x12b,0x134,0x13b])):
        actual = []
        for pc,(_,asm) in code.items():
            if not b+lo<=pc<b+hi or asm.startswith(("cmp","test","j")) or "nop" in asm:
                continue
            dst = asm.split()[-1].split(",")[-1]
            if dst.startswith("%") and register(dst) in watched:
                actual.append(pc-b)
        assert actual == writes, actual
    block(code,b+0x9d,"and $0xf,%ecx")
    block(code,b+0x104,"and $0xf,%ecx\nshl $0x6,%ecx\nadd %r9,%rcx\njmp *%rcx")
    block(code,b+0x124,"shl $0x5,%ecx\nlea (%rcx,%rcx,2),%r8d")
    result = {}
    for offset, jump, target, stride, reg in ((0xc7,0xd4,0x140,64,"r9"),
            (0xfd,0x10d,0xb40,64,"r9"),(0x134,0x13e,0x540,96,"rdx")):
        end, op = code[b+offset]
        assert op == f"lea {b+target-end:#x}(%rip),%{reg}"
        result[b+jump] = [b+target+i*stride for i in range(16)]
        assert all(pc in code for pc in result[b+jump])
    block(code,b+0xce,"shl $0x6,%ecx\nadd %r9,%rcx\njmp *%rcx")
    block(code,b+0x13b,"add %r8,%rdx\njmp *%rdx")
    return result


def trace_check(code, entries, jumps, globals_, *, export=None):
    # Facts denote equal GPR values (or equal flags) in both runs.
    # Payload loads always lose equality. SIMD data are unconstrained.
    start = frozenset(("rdi","rsi","rdx","rsp","rip","df"))
    pending = deque((pc,start) for pc in entries)
    states = {}
    public_globals = {"__x86_rep_movsb_threshold","__x86_rep_movsb_stop_threshold",
                      "__x86_string_control","__x86_shared_cache_size_half",
                      "__x86_shared_non_temporal_threshold","__x86_rep_stosb_threshold",
                      "__x86_memset_non_temporal_threshold"}
    vector_ops = set(("movaps movntdq movntps movups movd movq palignr pshufd punpcklbw punpcklwd "
                      "vmovdqa vmovdqa64 vmovdqu vmovdqu64 vmovups vmovntdq vmovaps vmovd vmovq "
                      "vmovdqu8 vbroadcastss vpbroadcastb vpbroadcastd vpshufb vpxor").split())
    while pending:
        pc, incoming = pending.popleft()
        if pc in states:
            incoming &= states[pc]
            if incoming == states[pc]:
                continue
        states[pc] = incoming
        facts = set(incoming)
        nxt, asm = code[pc]
        op, _, args = asm.partition(" ")
        operands = re.split(r",(?![^()]*\))",args)
        src, dst = operands[0], operands[-1]

        def require(ok):
            if not ok:
                raise ValueError(f"unproved libc instruction at {pc:#x}: {asm}")

        def equal(arg):
            if arg.startswith("$"):
                return True
            if arg.startswith("%"):
                if arg.startswith(("%xmm","%ymm","%zmm")):
                    return False
                return register(arg) in facts
            match = re.fullmatch(r"(-?0x[0-9a-f]+)\(%rip\)",arg)
            if match:
                require(globals_.get(nxt+int(match[1],16)) in public_globals)
                return True
            require("(" in arg)
            return False

        def write(arg, value):
            if not arg.startswith("%") or arg.startswith(("%xmm","%ymm","%zmm")):
                return
            name = register(arg)
            if value and (width(arg)>=4 or name in facts):
                facts.add(name)
            else:
                facts.discard(name)

        if "nop" in asm or op in ("vzeroupper","vzeroall","sfence") or asm=="xchg %ax,%ax":
            pass
        elif op == "ret":
            require("rsp" in facts and "df" in facts)
            continue
        elif op.startswith("j"):
            if args.startswith("*"):
                require(op=="jmp" and equal(args[1:]) and pc in jumps)
                pending.extend((target,incoming) for target in jumps[pc])
            else:
                flags = {"je":{"zf"},"jne":{"zf"},"ja":{"cf","zf"},"jae":{"cf"},
                         "jb":{"cf"},"jbe":{"cf","zf"},"jl":{"sf","of"},
                         "jge":{"sf","of"},"jg":{"zf","sf","of"},"jmp":set()}
                require(flags[op] <= facts)
                pending.append((int(args,16),incoming))
            if op=="jmp":
                continue
        elif op == "rep":
            require("rcx" in facts and "rdi" in facts and "df" in facts)
            require(args=="stos %al,%es:(%rdi)" or args=="movsb %ds:(%rsi),%es:(%rdi)" and "rsi" in facts)
        elif op in ("cld","std"):
            facts.add("df")
        else:
            for address in re.findall(r"\(([^)]*)\)",args):
                require(all(register(r) in facts for r in re.findall(r"%[a-z0-9]+",address)))
            for mask in re.findall(r"\{%(k\d+)\}",args):
                require(mask in facts)
            if op in ("mov","movzbl","movzwl"):
                write(dst,equal(src))
            elif op=="not":
                write(dst,equal(dst))
            elif op=="lea":
                write(dst,True)
            elif op in ("kmovd","kmovq"):
                require(dst=="%k1" and equal(src))
                facts.add("k1")
            elif op in vector_ops:
                # No instruction in this list reads or sets condition codes.
                write(dst,False)
            elif op in ("cmp","test","testb","and","or","xor","add","sub","inc","dec",
                        "shl","shr","neg","bzhi"):
                zero = op=="xor" and src==dst
                if op in ("shl","shr"):
                    require(src.startswith("$") and 0 < int(src[1:],16) < 8*width(dst))
                known = zero or all(equal(x) for x in operands)
                flags = {"cf","zf","sf","of"}
                if op in ("inc","dec"):
                    flags.remove("cf")
                facts.difference_update(flags)
                if known:
                    facts.update(flags)
                    if op in ("shl","shr") and src != "$0x1":
                        facts.discard("of")
                if op not in ("cmp","test","testb"):
                    write(dst,known)
            elif op=="xchg":
                left,right=equal(src),equal(dst)
                write(src,right)
                write(dst,left)
            elif op=="xtest":
                # The transaction state is part of the public machine context.
                facts.update(("cf","zf","sf","of"))
            else:
                require(op in ("prefetcht0","prefetcht1"))
        pending.append((nxt,frozenset(facts)))
    if export is not None:
        export(code, entries, states)
    return len(states)


def check(image, *, export=None):
    globals_ = symbol_map(image.path)
    implementations_by_resolver = [(base,implementations(image,resolver,globals_)) for base,resolver in
                                    (("__memcpy_","__new_memcpy_ifunc"),("__memset_","memset_ifunc"))]
    names = output("nm","-S",image.path).splitlines()
    for prefix, entries in implementations_by_resolver:
        code = {}
        jumps = {}
        for entry in entries:
            symbol, = (fields[3] for line in names if len(fields:=line.split())==4 and
                       int(fields[0],16)==entry and fields[3].startswith(prefix))
            body = instructions(image.path," "+symbol,"t")
            code.update(body)
            if symbol=="__memcpy_ssse3":
                jumps = alignment_jumps(body,entry)
        trace_check(code,entries,jumps,globals_,export=export)
    return tuple(len(entries) for _,entries in implementations_by_resolver)
