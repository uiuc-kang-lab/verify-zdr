"""Check construction of the scoped worker's callback field and its later unpacking."""
from pathlib import Path
import re
import struct
import tempfile

from check_cache import instructions
from check_sqrt import output
from check_wipe import block
from check_timed_poll import dominates
from compare_stack_wipe import relocations, rodata, symbols


def check_pthread_adapter(image,names,linked):
    adapter, = [pc for pc, n in names.items() if n.endswith("3sys6thread4unixNtB5_6Thread3new")]
    start, = [pc for pc, n in names.items() if n.endswith("6Thread3new12thread_start")]
    create = instructions(image, names[adapter], "T")
    block(create, adapter, """push %rbp
mov %rsp,%rbp
push %r15
push %r14
push %r12
push %rbx
sub $0x40,%rsp
mov %rsi,%rbx""")
    end, lea = create[adapter+0xb5]
    dest = re.fullmatch(r"lea (-?0x[0-9a-f]+)\(%rip\),%rdx", lea)
    if not dest or end + int(dest[1], 16) != start:
        raise ValueError("different pthread entry")
    block(create, end, f"""lea -0x28(%rbp),%rdi
lea -0x60(%rbp),%rsi
mov %rbx,%rcx
{linked(create,adapter+0xc7,"__pthread_create")}""")
    child = instructions(image, names[start], "t")
    drop = linked(child, start+0x184, "_9drop_slowBM_")
    dealloc = linked(child, start+0x197, "_14___rust_dealloc")
    handler, = [pc for pc, name in names.items() if name.endswith("3imp12make_handler")]
    block(child, start+0x172, f"""mov 0x8(%rbx),%r14
mov 0x10(%rbx),%r15
lock decq (%r12)
jne {start+0x18a:x}
mov %rbx,%rdi
{drop}
mov $0x18,%esi
mov $0x8,%edx
mov %rbx,%rdi
{dealloc}
xor %edi,%edi
call {handler:x}
mov %rax,-0x30(%rbp)
mov %r14,%rdi
call *0x18(%r15)""")


def capture(image):
    names = symbols(image)
    slots = relocations(image)

    def unique(prefix, fragment):
        address, = [pc for pc, name in names.items()
                    if re.match(prefix + r"[a-zA-Z0-9]+_" + fragment, name)
                    and "16supervised_model8exchange" in name]
        return address

    exchange = unique("_RINvNtNtCs", "14confined_nitro8protocol16supervised_model8exchangeIN")
    # The thread library functions also contain the exchange name as a type argument.
    scope = unique("_RINvNtNtCs", "3std6thread6scoped5scopeNC")
    spawn = unique("_RINvNtNtCs", "3std6thread9lifecycle15spawn_uncheckedNCNC")
    trampoline = unique("_RNSNvYNCINvNtNtCs", "3std6thread9lifecycle15spawn_unchecked")
    worker = unique("_RINvNtNtCs", "3std3sys9backtrace28___rust_begin_short_backtraceNCNCIN")
    hooks = unique("_RINvNtNtCs", "3std3sys9backtrace28___rust_begin_short_backtraceNCNCNCIN")
    code = instructions(image, names[exchange], "t")
    outer = instructions(image, names[scope], "t")

    def linked(code, pc, fragment):
        end, asm = code[pc]
        operand = re.fullmatch(r"call \*(-?0x[0-9a-f]+)\(%rip\)", asm)
        if not operand:
            raise ValueError("expected indirect call through relocation")
        name = names[slots[end + int(operand[1], 16)]]
        matches = name.endswith(fragment[1:]) if fragment.startswith("_") and not fragment.startswith("__") else name == fragment
        if not matches:
            raise ValueError("unexpected capture callee")
        return asm

    serve, = [pc for pc, name in names.items()
              if re.match(r"_RINvNtCs[a-zA-Z0-9]+_14confined_nitro8protocol11serve_model", name)]
    service = instructions(image, names[serve], "t")
    block(service, serve+0x1a, "mov 0x9b8(%rsp),%r14")
    block(service, serve+0x1d2, "mov %r14,0x28(%rsp)")
    block(service, serve+0x763, f"mov 0x28(%rsp),%rdx\ncall {exchange:x}")
    # Resolve all five arms of the bounded protocol dispatch. The other
    # indirect jump is a tail call after the service frame has been removed.
    pc = block(service, serve+0x4c0, f"""cmp $0x4,%al
ja {serve+0x562:x}
lea 0x4b0(%rsp),%rdi
movzbl %al,%eax""")
    end, asm = service[pc]
    lea = re.fullmatch(r"lea (-?0x[0-9a-f]+)\(%rip\),%rcx", asm)
    if not lea:
        raise ValueError("different protocol jump table")
    base = end + int(lea[1], 16)
    block(service, end, "movslq (%rcx,%rax,4),%rax\nadd %rcx,%rax\njmp *%rax")
    ro_base, ro_bytes = rodata(image)
    if not 0 <= base-ro_base <= len(ro_bytes)-20:
        raise ValueError("protocol dispatch outside read-only data")
    arms = [base+delta for delta in struct.unpack_from("<5i", ro_bytes, base-ro_base)]
    if not re.fullmatch(r"jmp \*-?0x[0-9a-f]+\(%rip\)", service[serve+0x17c][1]):
        raise ValueError("different protocol tail call")
    # A tail call through this slot targets a different text function.
    tail_end, tail_asm = service[serve+0x17c]
    tail_slot = tail_end + int(tail_asm.split("*")[1].split("(")[0], 16)
    if slots[tail_slot] not in names or slots[tail_slot] in service:
        raise ValueError("protocol tail call can return into the live frame")
    for offset in (0x1a, 0x1d2, 0x763):
        source = serve+offset
        dominates(service, serve+0x768, (source,service[source][0]), (serve+0x17c,),
                  jump_tables={serve+0x4e1: arms})

    channel, = [pc for pc, name in names.items() if "4mpmc12sync_channelIN" in name
                and "9Zeroizing" in name]
    # RDX is the callback argument. Keep its stack cell alive while scope runs.
    block(code, exchange, f"""push %r15
push %r14
push %rbx
sub $0x1e0,%rsp
mov %rcx,%r14
mov %rdi,%r15
mov %rsi,0x8(%rsp)
mov %rdx,0x10(%rsp)
lea 0x1f(%rsp),%rbx
mov %rbx,%rdi
{linked(code, exchange+0x24, "_4Slot3new")}
lea 0x30(%rsp),%rdi
mov $0x1,%esi
call {channel:x}
movups 0x30(%rsp),%xmm0
movups 0x40(%rsp),%xmm1
mov %rbx,0x1c0(%rsp)
movups %xmm1,0x30(%rsp)
lea 0x10(%rsp),%rax
mov %rax,0x1c8(%rsp)
mov %r15,0x1d0(%rsp)
lea 0x8(%rsp),%rax
mov %rax,0x1d8(%rsp)
movups %xmm0,0x40(%rsp)
lea 0x50(%rsp),%rdi
mov $0x170,%edx
mov %r14,%rsi
{linked(code, exchange+0x84, "memcpy")}""")
    next_pc, asm = code[exchange+0x8a]
    if not re.fullmatch(r"lea -?0x[0-9a-f]+\(%rip\),%rsi", asm):
        raise ValueError("different scope metadata load")
    block(code, next_pc, f"lea 0x30(%rsp),%rdi\ncall {scope:x}")

    # Scope's success path copies the referenced cell's address, dereferences
    # it, and puts the result at +16 in the closure passed by stack argument.
    spawn_site, = [pc for pc, (_, asm) in outer.items() if asm == f"call {spawn:x}"]
    scope_copy(outer, scope, spawn_site, linked)

    # The seventh stack argument at entry +8 is at RSP+0xd0 after this
    # prologue. On the ordinary allocation path the copied 48 bytes occupy
    # the prefix of the 88-byte box registered with the OS thread adapter.
    boxed = instructions(image, names[spawn], "t")
    block(boxed, spawn, """push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
sub $0x98,%rsp""")
    block(boxed, spawn+0x16e, f"""mov 0xd0(%rsp),%rax
movups (%rax),%xmm0
movups 0x10(%rax),%xmm1
movups 0x20(%rax),%xmm2
movaps %xmm2,0x60(%rsp)
movaps %xmm1,0x50(%rsp)
movaps %xmm0,0x40(%rsp)
movups 0x8(%rsp),%xmm0
movups 0x18(%rsp),%xmm1
movaps %xmm0,0x70(%rsp)
movaps %xmm1,0x80(%rsp)
test %r14,%r14
je {spawn+0x1b9:x}
add $0x10,%r14
mov %r14,%rdi
{linked(boxed,spawn+0x1b3,"_29increment_num_running_threads")}
{linked(boxed,spawn+0x1b9,"_35___rust_no_alloc_shim_is_unstable_v2")}
mov $0x58,%edi
mov $0x8,%esi
{linked(boxed,spawn+0x1c9,"_12___rust_alloc")}
test %rax,%rax
je {spawn+0x37f:x}
mov %rax,%r14
movaps 0x80(%rsp),%xmm0
movups %xmm0,0x40(%rax)
movaps 0x40(%rsp),%xmm0
movaps 0x50(%rsp),%xmm1
movaps 0x60(%rsp),%xmm2
movaps 0x70(%rsp),%xmm3
movups %xmm3,0x30(%rax)
movups %xmm2,0x20(%rax)
movups %xmm1,0x10(%rax)
movups %xmm0,(%rax)
mov %r12,0x50(%rax)
mov (%rsp),%rax
lock incq (%rax)
jle {spawn+0x39f:x}
mov (%rsp),%r13
{linked(boxed,spawn+0x220,"_35___rust_no_alloc_shim_is_unstable_v2")}
mov $0x18,%edi
mov $0x8,%esi
{linked(boxed,spawn+0x230,"_12___rust_alloc")}
test %rax,%rax
je {spawn+0x38f:x}
mov %r13,(%rax)
mov %r14,0x8(%rax)""")
    end, lea = boxed[spawn+0x246]
    table = re.fullmatch(r"lea (-?0x[0-9a-f]+)\(%rip\),%rcx", lea)
    if not table or slots[end+int(table[1], 16)+24] != trampoline:
        raise ValueError("different boxed worker dispatch target")
    block(boxed, end, f"""mov %rcx,0x10(%rax)
mov %r15,%rdi
mov %rax,%rsi
{linked(boxed,spawn+0x257,"_3std3sys6thread4unixNtB5_6Thread3new")}""")

    check_pthread_adapter(image,names,linked)

    # The thread entry receives a boxed closure. This path copies its first
    # 48 bytes to a separate stack record and passes that record to the worker.
    entry = instructions(image, names[trampoline], "t")
    block(entry, trampoline, f"""push %r15
push %r14
push %rbx
sub $0x70,%rsp
mov %rdi,%rbx
movups 0x30(%rdi),%xmm0
movups 0x40(%rdi),%xmm1
movaps %xmm1,0x60(%rsp)
movaps %xmm0,0x50(%rsp)
movups (%rdi),%xmm0
movups 0x10(%rdi),%xmm1
movups 0x20(%rdi),%xmm2
movaps %xmm0,0x20(%rsp)
movaps %xmm1,0x30(%rsp)
movaps %xmm2,0x40(%rsp)
movups 0x30(%rdi),%xmm0
movups 0x40(%rdi),%xmm1
movaps %xmm1,0x10(%rsp)
movaps %xmm0,(%rsp)
mov %rsp,%rdi
call {hooks:x}
lea 0x20(%rsp),%rdi
call {worker:x}""")
    store, = [pc for pc, (_, asm) in outer.items() if pc < spawn_site
              and asm == "mov (%rcx),%rax"]
    return {"capture_store": hex(outer[store][0]), "spawn_call": hex(spawn_site),
            "worker_call": hex(trampoline+0x56), "callback_offset": 0x10}


def scope_copy(code, start, spawn, linked):
    # Symbolic pointer provenance, with a distinct allocation for each live
    # object. Only the successful prefix to spawn is in scope.
    regs = {"%rsp": ("frame", 0), "%rdi": ("exchange", 0)}
    memory = {("exchange", 0x1c8-0x30): ("cell", 0), ("cell", 0): "callback"}
    unknown = object()

    def address(operand):
        match = re.fullmatch(r"(0x[0-9a-f]+)?\((%[a-z0-9]+)\)", operand)
        base = regs.get(match[2], unknown)
        if base is unknown:
            return unknown
        return base[0], base[1] + int(match[1] or "0", 16)

    def value(operand):
        if operand.startswith("%"):
            return regs.get(operand, unknown)
        if operand.startswith("$"):
            return int(operand[1:], 16)
        return memory.get(address(operand), unknown)

    def write(dest, val, size=8):
        if dest.startswith("%"):
            regs[dest] = val
        else:
            loc = address(dest)
            if loc is unknown:
                raise ValueError("unknown scope write destination")
            for key in list(memory):
                if key[0] == loc[0] and key[1] < loc[1]+size and loc[1] < key[1]+8:
                    del memory[key]
            if size == 8:
                memory[loc] = val

    calls = iter(["_18current_or_unnamed", "_35___rust_no_alloc_shim_is_unstable_v2",
                  "_12___rust_alloc", "memcpy"])
    pc = start
    while pc < spawn:
        end, asm = code[pc]
        op, _, args = asm.partition(" ")
        if op == "push" or op == "sub" and args.endswith(",%rsp"):
            size = 8 if op == "push" else int(args.split(",")[0][1:], 16)
            regs["%rsp"] = ("frame", regs["%rsp"][1] - size)
        elif op in {"mov", "movq", "movb", "lea"}:
            src, dest = args.split(",")
            write(dest, address(src) if op == "lea" else value(src), 1 if op == "movb" else 8)
        elif op == "call":
            target = next(calls)
            linked(code, pc, target)
            if target == "memcpy":
                src, dest = regs["%rsi"], regs["%rdi"]
                if src != ("exchange", 8) or dest[0] != "frame" or regs["%edx"] != 0x1a8:
                    raise ValueError("different scope capture copy")
                for offset in range(0, 0x1a8, 8):
                    memory[("frame", dest[1]+offset)] = memory.get(("exchange", 8+offset), unknown)
            for reg in ("%rax", "%rcx", "%rdx", "%rdi", "%rsi", "%r8", "%r9", "%r10", "%r11"):
                regs.pop(reg, None)
            for reg in ("%edx", "%edi", "%esi", "%r8d"):
                regs.pop(reg, None)
            if target == "_12___rust_alloc":
                regs["%rax"] = ("allocation", 0)
        elif op in {"je", "jle"}:
            dominates(code, spawn, (pc, end))
        elif op == "lock":
            if not args.startswith("incq ") or address(args[5:]) != ("allocation", 0):
                raise ValueError("different scope reference count")
        elif op == "xor" and args in {"%edx,%edx", "%r8d,%r8d"}:
            write(args.split(",")[0], 0)
        elif asm != "test %rax,%rax":
            raise ValueError("unclassified scope instruction " + asm)
        pc = end
    closure = memory[regs["%rsp"]]
    if next(calls, None) or memory.get((closure[0], closure[1]+16)) != "callback":
        raise ValueError("different callback passed to thread spawn")


def checked_capture(image):
    report = capture(image)
    store = int(report["capture_store"], 16)
    section, = [row.split() for row in output("objdump", "-h", image).splitlines()
                if row.split()[1:2] == [".text"]]
    offset = int(section[5], 16) + store - int(section[3], 16)
    data = bytearray(image.read_bytes())
    if data[offset:offset+4] != bytes.fromhex("48 89 84 24"):
        raise ValueError("unexpected capture store encoding")
    # Store the callback eight bytes away, in the neighboring capture.
    displacement = int.from_bytes(data[offset+4:offset+8], "little")
    data[offset+4:offset+8] = (displacement+8).to_bytes(4, "little")
    with tempfile.TemporaryDirectory() as directory:
        changed = Path(directory)/"service"
        changed.write_bytes(data)
        try:
            capture(changed)
        except ValueError as exc:
            if str(exc) != "different callback passed to thread spawn":
                raise
        else:
            raise ValueError("accepted displaced callback")
    return dict(report, rejected_displaced_callback=True)
