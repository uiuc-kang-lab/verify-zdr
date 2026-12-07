"""Audit bounded validation and canonicalization in both pinned executables."""
import re
from check_bpe_tables_native import indirect_target
from check_bpe_workspace import instruction_count
from check_cache import instructions
from check_composition_native import transfers
from check_record_address_flow import register
from check_wipe import block


def check(image, code):
    select = code("17rejection_padding6select")
    wrapper = code("9v3_prompt19prepare_padded_read")
    name, = (n for n in image.functions if re.search(r"15canonical_input6retain(?:\.llvm\.\d+)?$", n))
    retain = instructions(image.path, name, image.functions[name])
    s, w, r = map(min, (select, wrapper, retain))
    block(wrapper, w+0x11, f"cmp $0x40,%rdx\njbe {w+0x22:x}")
    end = block(wrapper, w+0x22, f"""mov %rsi,%rdi
mov %rsi,%r14
mov %rdx,%rsi
mov %rcx,%r15
call {s:x}
mov %rax,%r12
mov %edx,%ebp
mov %r14,%rdi
mov %rax,%rsi
call {r:x}
lea 0x8(%rsp),%r13
mov %r13,%rdi
mov %r14,%rsi
mov %r12,%rdx
mov %r15,%rcx""")
    assert image.names[indirect_target(image,wrapper[end])].endswith("9v3_prompt12prepare_read")
    check_scans(select, retain)
    rows = prefix_rows(wrapper,select,retain,end)
    # The PC schedule alone cannot catch an access moving to another byte.
    # Exercise the independent memory-row reconstruction on that change.
    wrong = dict(select)
    pc = s+0x46
    wrong[pc] = (select[pc][0],select[pc][1].replace("0x11(", "0x12("))
    try:
        prefix_rows(wrapper,wrong,retain,end)
    except AssertionError as error:
        assert str(error) == "different bounded template access sequence"
    else:
        raise ValueError("accepted a shifted template load")
    assert len(rows) == 4185+1637+sum(pc<=end and not w+0x17<=pc<w+0x22 for pc in wrapper)
    return (instruction_count(select, {0x11e:(63,64)}, {}),
            instruction_count(retain, {0x3a:(135,136)}, {}),len(rows))


def check_scans(select, retain):
    s, r = map(min, (select, retain))
    assert transfers(select, s, max(select)+1) == [f"jb {s+0x30:x}", "ret"]
    block(select, s, """push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
mov %rdi,-0x8(%rsp)
mov %rsi,-0x10(%rsp)
cmp $0x40,%rsi
sete %dl
mov $0x3f,%eax
xor %ecx,%ecx
xor %esi,%esi
xor %r9d,%r9d
nopw 0x0(%rax,%rax,1)""")
    block(select, s+0x11a, f"add $0xffffffffffffffff,%rax\njb {s+0x30:x}")
    accesses = []
    known_base = False
    for pc, (_, asm) in select.items():
        if not s+0x30 <= pc < s+0x11a:
            continue
        op, args = asm.split(" ", 1)
        assert op in ("mov","movzbl","cmp","cmpb","lea","test","and","sub","setae",
                      "setb","sete","setl","setne","setns","xor","or")
        if "(%rdi," in args and op != "lea":
            assert known_base
        dst = args.rsplit(",",1)[-1]
        if op not in ("test","cmp","cmpb") and dst.startswith("%"):
            assert register(dst) not in ("rsp","rax")
            if register(dst) == "rdi":
                known_base = asm == "mov -0x8(%rsp),%rdi"
        if "(" in args and op != "lea":
            accesses.append(asm)
    assert accesses == [
        "mov %r9b,-0x15(%rsp)", "mov %ecx,-0x14(%rsp)", "mov -0x8(%rsp),%rdi",
        "movzbl 0x11(%rdi,%rax,1),%r15d", "movzbl 0x12(%rdi,%rax,1),%r8d",
        "cmpb $0xc0,0x13(%rdi,%rax,1)", "cmpb $0xc0,0x14(%rdi,%rax,1)",
        "cmp %rax,-0x10(%rsp)", "mov -0x14(%rsp),%esi", "and -0x15(%rsp),%r10b"]
    block(select, s+0x124, "xor %eax,%eax\ntest %dl,%dl\ncmovne -0x10(%rsp),%rax\npop %rbx\npop %r12\npop %r13\npop %r14\npop %r15\npop %rbp\nret")
    block(retain, r, f"""add $0x11,%rsi
xor %eax,%eax
lea -0x1(%rsp),%rcx
nopl 0x0(%rax,%rax,1)
cmp $0x11,%rax
setae %dl
cmp %rsi,%rax
setb %r8b
and %dl,%r8b
neg %r8b
mov %r8b,-0x1(%rsp)
movzbl -0x1(%rsp),%edx
and %dl,(%rdi,%rax,1)
inc %rax
cmp $0x88,%rax
jne {r+0x10:x}
ret""")


def prefix_rows(wrapper, select, retain, read_call):
    """Reconstruct rows before entry to prepare_read, using only public bases.

    SP offsets are relative to entry to prepare_padded_read. Image offsets
    use the linked ELF addresses and acquire the common runtime image slide.
    Each memory row records read/write, base, displacement and byte width.
    """
    w, s, r = map(min, (wrapper, select, retain))
    block(wrapper, w, """push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
sub $0x18,%rsp
mov %rdi,%rbx""")
    depth = 0
    rows = []

    def emit(body, pc, index=None):
        nonlocal depth
        nxt, asm = body[pc]
        op, _, args = asm.partition(" ")
        effects = []
        if op in ("call","push"):
            depth -= 8
            effects.append(("write","stack",depth,8))
        if op in ("ret","pop"):
            effects.append(("read","stack",depth,8))
            depth += 8
        if op == "sub" and args.endswith(",%rsp"):
            assert args == "$0x18,%rsp"
            depth -= 24
        if op == "call" and args.startswith("*"):
            match = re.fullmatch(r"\*(-?0x[0-9a-f]+)\(%rip\)",args)
            effects.insert(0,("read","image",nxt+int(match[1],16),8))
        elif op != "lea" and "nop" not in op and "(" in args:
            match = re.search(r"(-?0x[0-9a-f]+)?\((%rsp|%rdi,%rax,1)\)",args)
            assert match, f"unknown memory row {asm}"
            offset = int(match[1] or "0",16)
            stack = match[2] == "%rsp"
            assert stack or index is not None
            address = ("stack",depth+offset) if stack else ("template",index+offset)
            if op in ("cmp","cmovne"):
                width = 8
            elif op == "mov":
                reg = args[:match.start()].rstrip(",") or args[match.end():].lstrip(",")
                width = 1 if reg.endswith("b") else 4 if reg.startswith("%e") else 8
            else:
                assert op in ("movzbl","cmpb","and")
                width = 1
            writes = match.end()==len(args) and op in ("mov","and")
            if not writes or op == "and":
                effects.append(("read",*address,width))
            if writes:
                effects.append(("write",*address,width))
        rows.append((pc,tuple(effects)))

    def span(body, lo, hi, index=None):
        for pc in body:
            if lo <= pc < hi:
                emit(body,pc,index)

    span(wrapper,w,w+0x17)
    span(wrapper,w+0x22,w+0x33)
    span(select,s,s+0x30)
    for i in reversed(range(64)):
        span(select,s+0x30,s+0x124,i)
    span(select,s+0x124,max(select)+1)
    span(wrapper,w+0x33,w+0x43)
    span(retain,r,r+0x10)
    for i in range(136):
        span(retain,r+0x10,r+0x3c,i)
    span(retain,r+0x3c,max(retain)+1)
    span(wrapper,w+0x43,wrapper[read_call][0])
    assert depth == -6*8-24-8 and rows[-1][0] == read_call
    template = [effect for _,effects in rows for effect in effects if effect[1]=="template"]
    assert template == ([("read","template",17+i+j,1) for i in reversed(range(64)) for j in range(4)]
                       + [(mode,"template",i,1) for i in range(136) for mode in ("read","write")]), "different bounded template access sequence"
    return rows
