"""Check two-run address and control equality through each fixed piece scan."""
import re
import struct

from check_record_address_flow import audit, register
from check_wipe import block


def writes(body, reg):
    # Explicit register writes in the pinned integer kernels. Calls preserve
    # the callee-saved registers checked this way.
    result = []
    for pc, (_, asm) in body.items():
        op, _, args = asm.partition(" ")
        dest = args.rsplit(",", 1)[-1]
        if (op not in ("push", "test", "cmp") and "nop" not in asm
                and re.fullmatch(r"%[a-z0-9]+", dest) and register(dest) == reg):
            result.append((pc-min(body), asm))
    return result


def with_category_base(body, offset, source, dest):
    # Only this descriptor field is supplied equal in both runs. Substituting
    # an immediate summarizes the loaded value for the equality analysis.
    # The preceding straight-line prologue preserves the argument register.
    pc = min(body) + offset
    block(body, pc, f"mov 0x20(%{source}),%{dest}")
    changed = body.copy()
    changed[pc] = body[pc][0], f"mov $0x0,%{dest}"
    return changed


def check_piece_flow(image, length, gather, scan):
    g, s, p = map(min, (gather, scan, length))
    prologue = "push %rbp\npush %r15\npush %r14\npush %r13\npush %r12\npush %rbx"
    block(gather, g, prologue + """
movabs $0x100000000000000,%rcx
mov 0x28(%rdi),%rdx
add %rsi,%rdx
cmp 0x8(%rdi),%rsi
setb %sil""")
    gather_body = with_category_base(gather, 0x23, "rdi", "rdi")
    audit(image, gather_body, {"rdi"}, {})
    # Use the private logical source index in place of the physical counter.
    pc = g + 0x41
    block(gather, pc, "mov (%rdi,%rbx,8),%r14")
    gather_body[pc] = gather[pc][0], "mov (%rdi,%rdx,8),%r14"
    try:
        audit(image, gather_body, {"rdi"}, {})
    except ValueError as err:
        assert "data address can differ" in str(err)
    else:
        raise ValueError("accepted private gather index")

    block(scan, s, prologue + """
mov %rdx,-0x8(%rsp)
mov %rdi,-0x20(%rsp)
mov 0x8(%rsi),%rdx""")
    mode_body = with_category_base(scan, 0x18, "rsi", "r8")
    nxt, lea = scan[s+0x57]
    disp, = re.findall(r"lea (-?0x[0-9a-f]+)\(%rip\),%r9", lea)
    table = nxt + int(disp, 16)
    assert writes(scan, "rdx") == [(0x14, "mov 0x8(%rsi),%rdx"), (0x54, "movzbl %cl,%edx")]
    assert writes(scan, "r9") == [(0x1c, "mov 0x28(%rsi),%r9"), (0x57, lea)]
    assert not any(offset < 0x54 for offset, _ in writes(scan, "rcx"))
    block(scan, s+0x5e, """movslq (%r9,%rdx,4),%rsi
add %r9,%rsi
xor %r10d,%r10d
xor %r13d,%r13d
xor %r11d,%r11d
xor %r14d,%r14d
jmp *%rsi""")
    block(scan, s+0x14d, "movslq (%r9,%rdx,4),%rsi\nadd %r9,%rsi\njmp *%rsi")
    for delta in struct.unpack("<4i", image.data(".rodata", table, 16)):
        for off in (0x71, 0x154):
            pc = s+off
            assert scan[pc][1] == "jmp *%rsi"
            mode_body[pc] = scan[pc][0], f"jmp {table+delta:x}"
        audit(image, mode_body, {"rdi","rsi","rcx"}, {})

    # The descriptor argument is identical even when its length, start and
    # shifted slice pointers differ. The output of each scan is a distinct
    # 32-byte stack range. Discard all stack equality facts on each scan.
    block(length, p, prologue + """
sub $0xa8,%rsp
mov %rdi,%r12
mov 0x8(%rdi),%rbp
mov %rbp,0x30(%rsp)
decq (%rsi)
xor %esi,%esi""")
    assert writes(length, "r12")[0] == (0x11, "mov %rdi,%r12")
    assert [op for _, op in writes(length, "r12")[1:]] == ["pop %r12"]
    for off, setup in (
        (0x20, "xor %esi,%esi"),
        (0x32, "mov %r12,%rdi\nmov %r14,%rsi"),
        (0x4a, "mov %r12,%rdi\nmov %rbx,%rsi"),
    ):
        block(length, p+off, setup + f"\ncall {g:x}")
    for off, dest, setup in (
        (0x131, 0x48, "xor %ecx,%ecx"),
        (0x14a, 0x68, "mov %rbp,%rdx\nmov $0x1,%ecx"),
        (0x169, 0x88, "mov $0x2,%ecx"),
        (0x17e, 0x10, "xor %edx,%edx\nmov $0x3,%ecx"),
    ):
        block(length, p+off, f"lea {dest:#x}(%rsp),%rdi\nmov %r12,%rsi\n{setup}\ncall {s:x}")
    audit(image, length, {"rdi","rsi"}, {g:{"rdi"}, s:{"rdi","rsi","rcx"}}, forget_stack_at={s})
