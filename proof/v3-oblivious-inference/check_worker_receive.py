"""Check the supervised worker's receive branches and pre-callback memory ranges."""
from pathlib import Path
import re
import tempfile

from check_cache import instructions
from check_generation_value import memcpy_extents
from check_sqrt import output
from check_rounds import width
from check_wipe import block
from check_timed_poll import dominates
from compare_stack_wipe import relocations, symbols


def channel_tags_at_capacity_one(image, names, slots):
    constructor, = [pc for pc, name in names.items()
                    if "4mpmc12sync_channelIN" in name and "9Zeroizing" in name]
    code = instructions(image, names[constructor], "t")
    exchange, = [name for name in names.values()
                 if re.match(r"_RINvNtNtCs[a-zA-Z0-9]+_14confined_nitro8protocol16supervised_model8exchangeIN", name)]
    caller = instructions(image, exchange, "t")
    block(caller, min(caller)+0x2a, f"""lea 0x30(%rsp),%rdi
mov $0x1,%esi
call {constructor:x}""")
    block(code, constructor, f"""push %r15
push %r14
push %r13
push %r12
push %rbx
mov %rdi,%rbx
test %rsi,%rsi
je {constructor+0x16c:x}""")
    # The capacity one argument makes this JE infeasible. Leave every other
    # conditional edge nondeterministic, including both allocation outcomes.
    entry_branch = constructor+0xf
    code[entry_branch] = (code[entry_branch][0], "nop")
    block(code, constructor+0x165, f"xor %ecx,%ecx\njmp {constructor+0x1f4:x}")
    block(code, constructor+0x1f4, """mov %rcx,(%rbx)
mov %rax,0x8(%rbx)
mov %rcx,0x10(%rbx)
mov %rax,0x18(%rbx)
mov %rbx,%rax
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
ret""")
    if [pc for pc, (_, asm) in code.items() if asm == "ret"] != [constructor+0x20f]:
        raise ValueError("different channel return sites")
    stops = []
    for offset in (0x21a, 0x22a):
        end, asm = code[constructor+offset]
        operand = re.fullmatch(r"call \*(-?0x[0-9a-f]+)\(%rip\)", asm)
        if not operand or not names[slots[end+int(operand[1], 16)]].endswith("18handle_alloc_error"):
            raise ValueError("different channel allocation failure target")
        stops.append(constructor+offset)
    join = constructor+0x1f4
    # Require the zeroing jump to be the only feasible incoming edge to the
    # stores. Merely visiting that jump sometime earlier would be insufficient.
    for pc, (end, asm) in code.items():
        if pc == constructor+0x167:
            continue
        op, _, dest = asm.partition(" ")
        if op.startswith("j") and int(dest, 16) == join:
            raise ValueError("unexpected channel return edge")
    dominates(code, join, (constructor+0x167, join), stops)
    dominates(code, constructor+0x20f, (join, code[join][0]), stops)
    for pc, (_, asm) in code.items():
        if constructor+0xc <= pc < join and re.search(r",%(?:rbx|ebx|bx|bl|bh)$", asm):
            raise ValueError("channel constructor loses the output pointer")
    return 0


def array_result(image, callee, slots, names):
    code = instructions(image, callee, "t")
    entry = min(code)
    block(code, entry, """push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
sub $0x498,%rsp
mov %rsi,%r14
mov %rdi,0x28(%rsp)""")
    pc = block(code, entry+0x615, """mov 0x28(%rsp),%rbx
lea 0x1(%rbx),%rdi
lea 0x78(%rsp),%rsi
mov $0x41c,%edx""")
    end, asm = code[pc]
    operand = re.fullmatch(r"call \*(-?0x[0-9a-f]+)\(%rip\)", asm)
    if not operand or names[slots[end + int(operand[1], 16)]] != "memcpy":
        raise ValueError("different array result copy")
    block(code, end, """xor %eax,%eax
mov %al,(%rbx)
mov %rbx,%rax
add $0x498,%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
ret""")
    block(code, entry+0x647, f"""mov 0x28(%rsp),%rbx
movb $0x1,0x1(%rbx)
jmp {entry+0x65b:x}
mov 0x28(%rsp),%rbx
movb $0x0,0x1(%rbx)
mov $0x1,%al
jmp {entry+0x630:x}""")
    if [pc for pc, (_, asm) in code.items() if asm == "ret"] != [entry+0x646]:
        raise ValueError("different array receive returns")
    # The saved output address occupies [40,48) in the receiver frame.
    # Check direct RSP-relative writes over the entire function, including
    # unaligned/vector writes whose starting offset might precede the cell.
    for pc, (_, asm) in code.items():
        if pc < entry+0x14 or entry+0x635 <= pc <= entry+0x646:
            continue
        if re.search(r",%(?:rsp|esp|sp|spl)$", asm) or asm.startswith(("push", "pop", "leave", "enter")):
            raise ValueError("array receiver changes its live frame")
        if "(%rsp," in asm:
            raise ValueError("indexed array receiver frame access")
        op, _, args = asm.partition(" ")
        if op == "lock":
            op, _, args = args.partition(" ")
        dest = re.fullmatch(r"(.+),(-?0x[0-9a-f]+)?\(%rsp\)", args)
        if not dest:
            if asm.endswith("(%rsp)"):
                raise ValueError("unclassified receiver frame operand")
            continue
        src, offset = dest[1], int(dest[2] or "0", 16)
        if op == "mov" and src.startswith("%"):
            size = width(src)
        elif op in {"movq", "orl", "movaps", "movups"}:
            size = {"movq": 8, "orl": 4, "movaps": 16, "movups": 16}[op]
        else:
            raise ValueError("unclassified receiver frame write")
        if offset < 48 and 40 < offset+size and pc != entry+0x14:
            raise ValueError("direct write overlaps saved receive output")
    # Every incoming edge to this contiguous region enters one of the three
    # complete constructors. Their only call is the verified copy above.
    gates = {entry+offset for offset in (0x615, 0x647, 0x652)}
    for pc, (end, asm) in code.items():
        if entry+0x615 <= pc < entry+0x65f:
            continue
        op, _, dest = asm.partition(" ")
        edges = [] if op in ("ret", "ud2", "jmp") else [end]
        if op.startswith("j"):
            edges.append(int(dest, 16))
        if any(entry+0x615 <= edge < entry+0x65f and edge not in gates for edge in edges):
            raise ValueError("branch bypasses array result setup")


def worker_receive(image):
    names = symbols(image)
    slots = relocations(image)
    worker, = [name for name in names.values() if "28___rust_begin_short_backtraceNCNCINv" in name
               and "16supervised_model8exchange" in name]
    code = instructions(image, worker, "t")
    entry = min(code)
    closed = entry + 0x250
    copy = entry + 0x70
    block(code, entry, f"""push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
sub $0x878,%rsp
mov %rdi,%r14
mov (%rdi),%rbx
mov 0x8(%rdi),%r15
lea 0x458(%rsp),%rdi
mov %r15,%rsi
mov $0xffffffff,%ecx
test %rbx,%rbx
je {entry+0x49:x}
cmp $0x1,%ebx
jne {entry+0x5d:x}""")
    for site, variant in ((0x35, "list"), (0x49, "array"), (0x5d, "zero")):
        end, asm = code[entry+site]
        match = re.fullmatch(r"call ([0-9a-f]+)", asm)
        if not match:
            raise ValueError("different receive call")
        callee = names[int(match[1], 16)]
        if not re.search(r"4mpmc\d+" + variant + r"IN.*7ChannelIN.*9ZeroizingAhj41c_EE4recvCs", callee):
            raise ValueError("different channel receive target")
        if variant == "array":
            array_entry = int(match[1], 16)
            array_result(image, callee, slots, names)
        branch = f"jne {copy:x}\njmp {closed:x}" if site != 0x5d else f"je {closed:x}"
        block(code, end, "cmpb $0x1,0x458(%rsp)\n" + branch)

    # The disconnected path and all post-initialization paths stay outside
    # the receive/initializer prefix, including paths looping within cleanup.
    for pc, (_, asm) in code.items():
        if pc < entry + 0x8c:
            continue
        op, _, dest = asm.partition(" ")
        if op.startswith("j") and (not re.fullmatch("[0-9a-f]+", dest)
                                   or int(dest, 16) < entry + 0x8c):
            raise ValueError("branch can reenter the callback prefix")

    count_pc = block(code, copy, "lea 0x459(%rsp),%rsi\nlea 0x3c(%rsp),%rdi")
    call_pc, load = code[count_pc]
    count = re.fullmatch(r"mov \$(0x[0-9a-f]+),%edx", load)
    if not count:
        raise ValueError("different copy count setup")
    length = int(count[1], 16)
    next_pc, call = code[call_pc]
    operand = re.fullmatch(r"call \*(-?0x[0-9a-f]+)\(%rip\)", call)
    if not operand:
        raise ValueError("different worker copy call")
    start = slots[next_pc + int(operand[1], 16)]
    stop, = [pc for pc, name in names.items() if name == "memmove"]
    block(code, next_pc, "call *0x10(%r14)")

    # The trampoline passes caller RSP+0x20. Worker RSP lies below the
    # return address, six saved registers and the private local frame.
    cell = 0x878 + 6*8 + 8 + 0x20 + 0x10
    dest, src = 0x3c, 0x459
    if dest + length > cell and dest < cell + 8:
        raise ValueError("worker copy overwrites callback")
    if not (dest + length <= 0x458 and src + length <= 0x878 and length == 0x41c):
        raise ValueError("different receive buffer extent")
    memcpy_extents(image, start, stop, (length,))
    tag = channel_tags_at_capacity_one(image, names, slots)
    return dict(capacity_one_receiver_tag=tag, receive_paths=3, copy_bytes=length, callback_stack_offset=cell,
                count_site=hex(count_pc), array_entry=hex(array_entry))


def checked_worker_receive(image):
    result = worker_receive(image)
    pc = int(result["count_site"], 16)
    section, = [row.split() for row in output("objdump", "-h", image).splitlines()
                if row.split()[1:2] == [".text"]]
    bias = int(section[5], 16) - int(section[3], 16)
    length = result["callback_stack_offset"] - 0x3c + 1
    # Change one copy length, then independently move an eight-byte frame
    # store four bytes so it overlaps the saved output pointer by four bytes.
    mutations = [
        (pc, bytes.fromhex("ba 1c 04 00 00"), b"\xba"+length.to_bytes(4, "little"),
         "worker copy overwrites callback"),
        (int(result["array_entry"], 16)+0x32, bytes.fromhex("48 89 44 24 20"),
         bytes.fromhex("48 89 44 24 24"), "direct write overlaps saved receive output"),
    ]
    with tempfile.TemporaryDirectory() as directory:
        changed = Path(directory) / "service"
        original = image.read_bytes()
        for pc, expected, replacement, diagnostic in mutations:
            offset = pc+bias
            if original[offset:offset+len(expected)] != expected:
                raise ValueError("unexpected receive mutation encoding")
            changed.write_bytes(original[:offset]+replacement+original[offset+len(expected):])
            try:
                worker_receive(changed)
            except ValueError as exc:
                if str(exc) != diagnostic:
                    raise
            else:
                raise ValueError("accepted overlapping worker write")
    return dict(result, rejected_overlapping_copy=True, rejected_overlapping_spill=True)
