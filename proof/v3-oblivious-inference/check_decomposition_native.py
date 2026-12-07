"""Check the full decomposition kernel in both staged contiguous client binaries."""
import argparse
from pathlib import Path
import re
import subprocess

from check_cache import instructions
from check_wipe import block
from compare_response_decoder import Image, digest
from trusted_mailbox_epoch import ALIGNED_ENCODER

CLIENT = "21638df6f9c2702a6e049dd507a50dc6489efbc846fa9cc9e8c2052f41c9319f"
HELPER = "42ada336a8106819198abbdb7e3f89c76fabd946d25944cfb89b2bbc118f14e2"
BATCH_CLIENT = "cd155e308483c5cca8e4b07dfc1481c632f45ec74bc463603dafcfbebc328af1"
BATCH_HELPER = "5c54649dfb438695383df26987cdcfa9875c1d85006dc8e38e78e4376cc5adc7"
BYTE_CLIENT = "aa5339e6e0f560c188ec362a9b2b3de4a8a60db52c57ac82df75643c693148d3"
BYTE_HELPER = "9eac6bb39a3e5eb6f64102cb01cd7d4bc3a50b0d47ca91b65aeb4685b3d7f2e3"
BORROWED_CLIENT = "f824b83acf69207fb47e0f244141157955fc30dc90ed39f26b4160a0ce5aa63b"
BORROWED_HELPER = "4be406cc2c88a88d0a83fe1e07dbb297a9497818ed0ab548f5a260b002daf183"
FORMATTED_CLIENT = "ca7e537855b6c5de31f60ec1afeca2d5843ad9f9acfecb5a0b8594b711bccde0"
FORMATTED_HELPER = "3d2478c821e55947c9c42d5446ead99b13dc3587a03431cbff7aacf0455c7b44"
TABLE = "30bc388f9049a3fdad8f434db64cebd461742d8287a50081949de2d0908c4aee"


def check_template(image, guarded, formatted):
    prepare = instructions(image.path, "9v3_prompt7prepare", "T")
    name, = (n for n in image.functions if "15encode_selected" in n)
    encode = instructions(image.path, name, "t")
    root, entry, batch = min(prepare), min(encode), min(guarded)

    def target(pc, suffix):
        end, asm = prepare[pc]
        disp = re.fullmatch(r"call \*(-?0x[0-9a-f]+)\(%rip\)", asm)
        if not disp or not image.names[image.slots[end + int(disp[1],16)]].endswith(suffix):
            raise ValueError("different format or validation callee")

    if formatted:
        block(prepare, root+0x7a, """sub $0x8,%rsp
lea 0xb0(%rsp),%rdi
lea 0x28(%rsp),%r12
xor %esi,%esi
mov %r13,%rcx
mov %r15,%r8
mov %r12,%r9
push $0x85""")
        target(root+0x9b, "11format_chat")
        block(prepare, root+0xbf, "mov 0xb0(%rsp),%rbp")
        block(prepare, root+0xf5, f"""mov %r12,0x10(%rsp)
mov %rbp,0x18(%rsp)
movq $0x1,0x8(%rsp)
lea 0x8(%rsp),%rsi
mov $0x105,%ecx
mov $0x105,%r9d
mov %rbx,%rdi
mov %r14,%rdx
lea 0xa8(%rsp),%r8
push $0x105
push %r13
call {entry:x}""")
        # The only intervening calls initialize the two fixed-size scratch areas.
        calls = [asm for pc, (_, asm) in prepare.items()
                 if root+0x9b < pc < root+0x12d and asm.startswith("call")]
        if calls != ["call *%r15"] * 2:
            raise ValueError("unexpected call between format and encode")
        end, load = prepare[root+0xcf]
        disp = re.fullmatch(r"mov (-?0x[0-9a-f]+)\(%rip\),%r15", load)
        slot = end + int(disp[1],16)
        block(prepare, root+0xd6, "mov $0x414,%edx\nxor %esi,%esi\ncall *%r15")
        block(prepare, root+0xe8, "mov $0x105,%edx\nmov %r13,%rdi\nxor %esi,%esi\ncall *%r15")
        block(encode, entry+0x1c, "mov %rsi,%rbx")
        block(encode, entry+0x54, f"""mov 0x8(%rbx),%rsi
mov 0x10(%rbx),%rdx
cmpl $0x1,(%rbx)
jne {entry+0xc7:x}
lea 0x20(%rsp),%rdi
mov 0x40(%rsp),%rbx
mov %rbx,%rcx
mov %rbp,%r8
call {batch:x}""")
    else:
        # After subtracting eight the formatter sees rsp+40, i.e. the same
        # rsp+32 used for validation and passed as the template option.
        block(prepare, root+0x7a, """sub $0x8,%rsp
lea 0xb0(%rsp),%rdi
lea 0x28(%rsp),%r9
xor %esi,%esi
mov %r12,%rcx
mov %r15,%r8
push $0x85""")
        target(root+0x98, "11format_chat")
        block(prepare, root+0x9e, "add $0x10,%rsp")
        block(prepare, root+0xef, f"""cmp $0x85,%r13
ja {root+0x114:x}
lea 0x8(%rsp),%rdi
lea 0x20(%rsp),%rsi
mov %r13,%rdx""")
        target(root+0x105, "8converts9from_utf8")
        block(prepare, root+0x12f, f"""mov 0x10(%rsp),%rsi
mov 0x18(%rsp),%rdx
lea 0x20(%rsp),%rcx
mov $0x105,%r9d
mov %rbx,%rdi
mov %r14,%r8
push $0x105
push %r12
push $0x105
push %r15
call {entry:x}""")
        block(encode, entry+0x19, "mov %rcx,%r14")
        block(encode, entry+0x96, f"""test %r14,%r14
je {entry+0x101:x}
lea 0x20(%rsp),%rdi
mov %r14,%rsi
mov %r8,%rbx
mov %rcx,%r14
call {batch:x}""")
    block(guarded, batch+0x19, "mov %rdx,%rbp\nmov %rsi,%r12")
    block(guarded, batch+0x2a, "mov $0xc78,%edx\nmov %r14,%rdi\nxor %esi,%esi")
    # Only the public 3192-byte batch initialization can call out before pack.
    calls = [(pc,end,asm) for pc,(end,asm) in guarded.items() if pc < batch+0x43 and asm.startswith("call")]
    (zero_pc,zero_end,zero_asm), = calls
    displacement = re.fullmatch(r"call \*(-?0x[0-9a-f]+)\(%rip\)", zero_asm)
    zero_slot = zero_end + int(displacement[1],16)
    if formatted and slot != zero_slot:
        raise ValueError("different formatter scratch initializer")
    relocs = subprocess.check_output(["readelf", "-Wr", image.path], text=True)
    resolver = re.search(rf"^0*{zero_slot:x}\s+\S+\s+R_X86_64_IRELATIVE\s+([0-9a-f]+)$", relocs, re.M)
    if zero_pc != batch+0x34 or not resolver or image.names[int(resolver[1],16)] != "memset_ifunc":
        raise ValueError("different pre-pack initialization")
    block(guarded, batch+0x3a, "mov %r12,%rdi\nmov %rbp,%rsi\nmov %r14,%rdx")


def check_pack(binary, caller, scan_all, borrowed):
    pack = instructions(binary, "19decomposition_batch4pack", "t")
    start = min(pack)
    first, = [pc for pc, (_, asm) in caller.items() if asm == f"call {start:x}"]
    second, = [pc for pc, (_, asm) in caller.items() if asm == f"call {scan_all:x}"]
    if first >= second or any(asm.startswith(("j", "call", "ret")) for pc, (_, asm) in caller.items()
                              if first < pc < second):
        raise ValueError("scan does not follow pack")
    root = min(caller)
    if not borrowed:
        block(caller, root+0x27, f"cmp $0x86,%rdx\nmov %rcx,0x20(%rsp)\nmov %r8,0x8(%rsp)\njae {root+0x5bd:x}")
    block(pack, start+0x1b, "mov $0x3,%eax")
    block(pack, start+0x42, "mov %rdx,%rcx")
    block(pack, start+0x227, f"add $0x4,%rax\nadd $0x60,%rcx\ncmp $0x87,%rax\njne {start+0x50:x}")
    accesses = []
    allowed = set("""add and andps cmovb cmovl cmovns cmovs cmp jne mov movd movdqa movq
        movzbl movzwl or orps paddq pand pandn pcmpeqb pcmpeqd pcmpgtb pcmpgtd pminub pop por
        pshufd pslld punpcklbw punpcklwd push pxor ret shl shufps test xor""".split())
    for pc, (_, asm) in pack.items():
        if re.fullmatch(r"(?:data16 |cs )*nopw 0x0\(%rax,%rax,1\)", asm):
            continue
        op = asm.split()[0]
        if op not in allowed or op == "jne" and pc != start+0x235:
            raise ValueError(f"unexpected packing instruction {asm}")
        if op in ("push", "pop", "ret") and asm not in ("push %rbx", "pop %rbx", "ret"):
            raise ValueError("different stack operation")
        # Before the final scalar tail the only writes to address registers
        # are the public initializers and increments checked above.
        dest = asm.split(",")[-1]
        if pc < start+0x23b and dest in ("%di", "%edi", "%rdi", "%edx", "%rdx",
                                         "%eax", "%rax", "%ecx", "%rcx"):
            if op not in ("cmp", "test") and pc-start not in (0x1b, 0x42, 0x227, 0x22b):
                raise ValueError("unexpected packing address register write")
        if dest in ("%rdx", "%edx", "%rsp", "%esp"):
            raise ValueError("changed output or stack base")
        if "(" in asm and "(%rip)" not in asm:
            accesses.append(asm)
    if accesses != [
        "movd -0x2(%rdi,%rax,1),%xmm12", "movd -0x3(%rdi,%rax,1),%xmm10",
        "movd -0x1(%rdi,%rax,1),%xmm15", "movd (%rdi,%rax,1),%xmm12",
        "movd %xmm7,(%rcx)", "movd %xmm3,0x18(%rcx)", "movd %xmm3,0x30(%rcx)",
        "movd %xmm3,0x48(%rcx)", "movzbl 0x85(%rdi),%r9d", "movzbl 0x84(%rdi),%r8d",
        "movzbl 0x86(%rdi),%eax", "movzbl 0x87(%rdi),%edi", "mov %eax,0xc60(%rdx)"
    ]:
        raise ValueError("different packing buffer accesses")


def check_borrowed_scan(image, *, indexed=False):
    scan = instructions(image.path, "18decomposition_scan4scan", "t")
    batch = instructions(image.path, "19decomposition_batch8scan_all", "t")
    base, entry = min(scan), min(batch)
    end = block(batch, entry, """push %r15
push %r14
push %rbx
mov %rdi,%rbx
add $0x8,%rbx
mov $0xc78,%r15d""")
    end, load = batch[end]
    disp = re.fullmatch(r"lea (-0x[0-9a-f]+)\(%rip\),%r14", load)
    table = end + int(disp[1], 16)
    if table % 4096 or digest(image.data(".rodata", table, 49440)) != TABLE:
        raise ValueError("different batch decomposition table")
    end = block(batch, end, f"""nopl 0x0(%rax)
mov -0x8(%rbx),%esi
mov %r14,%rdi
mov %rbx,%rdx
call {base:x}
mov %eax,-0x4(%rbx)
add $0x18,%rbx
add $0xffffffffffffffe8,%r15
jne {entry+0x20:x}
pop %rbx
pop %r14
pop %r15
ret""")
    if end != batch[max(batch)][0]:
        raise ValueError("incomplete batch loop")
    if indexed:
        block(scan, base, "mov %rdx,%rcx\nmovd %esi,%xmm0\nmov $0x1,%r8d\nmov $0x8,%eax")
        block(scan, base+0x68, f"add $0x18,%rax\ncmp $0xc128,%rax\njne {base+0x20:x}")
        expected = ["cmp %esi,-0x8(%rdi,%rax,1)", "mov %r8d,-0x8(%rsp)", "mov -0x8(%rsp),%r10d",
                    "movdqu (%rdi,%rax,1),%xmm1", "mov -0x4(%rdi,%rax,1),%r8d", "mov %eax,-0x4(%rsp)",
                    "mov -0x4(%rsp),%esi", "movups %xmm1,(%rcx)"]
    else:
        block(scan, base, "mov %rdx,%rcx\nmovd %esi,%xmm0\nmov $0x1,%r8d\nmov $0xc138,%eax")
        block(scan, base+0x65, f"add $0xffffffffffffffe8,%rax\nadd $0x18,%rdi\ncmp $0x30,%rax\njae {base+0x20:x}")
        expected = ["cmp %esi,(%rdi)", "mov %r9d,-0x8(%rsp)", "mov -0x8(%rsp),%r9d",
                    "movdqu 0x8(%rdi),%xmm1", "mov 0x4(%rdi),%r8d", "mov %eax,-0x4(%rsp)",
                    "mov -0x4(%rsp),%esi", "movups %xmm1,(%rcx)"]
    accesses = []
    for pc, (_, asm) in scan.items():
        op = asm.split()[0]
        if op.startswith(("j", "call", "ret")) and pc not in (base+(0x72 if indexed else 0x71), max(scan)):
            raise ValueError("unexpected decomposition control transfer")
        if op not in ("lea", "nopw") and "(" in asm:
            accesses.append(asm)
    if accesses != expected:
        raise ValueError("different scan operands")
    return entry


def check_borrowed(image, formatted):
    entry = check_borrowed_scan(image)
    guarded = instructions(image.path, "19decomposition_batch7guarded", "t")
    check_template(image, guarded, formatted)
    check_pack(image.path, guarded, entry, True)


def check(binary, checksum, *, padded=False, byte_slots=False, borrowed=False, formatted=False):
    image = Image(binary, checksum)
    if borrowed:
        check_borrowed(image, formatted)
        return
    code = instructions(binary, "18decomposition_scan4scan", "t")
    base = min(code)
    after, load = code[base + 4]
    disp = re.fullmatch(r"lea (-0x[0-9a-f]+)\(%rip\),%rax", load)
    table = after + int(disp[1], 16)
    if table % 4096 or digest(image.data(".rodata", table, 49440)) != TABLE:
        raise ValueError("different decomposition table")
    block(code, base + 11, "mov $0x1,%ecx\nmov $0xc138,%edx")
    block(code, base + 0x64, f"""add $0xffffffffffffffe8,%rdx
add $0x18,%rax
cmp $0x30,%rdx
jae {base+0x20:x}""")
    if code[max(code)][1] != "ret":
        raise ValueError("missing final return")
    allowed = set("""movd mov cmp xor sete neg movdqu pshufd pand pandn movdqa por
                     and add jae sbb movabs mul sub imul shr movzwl movsd shufps
                     punpckldq punpcklqdq pxor movups test ret""".split())
    accesses = []
    for pc, (_, asm) in code.items():
        op = asm.split()[0]
        if (op.startswith("j") and pc != base + 0x70) or (op == "ret" and pc != max(code)):
            raise ValueError("extra control transfer")
        dest = asm.split(",")[-1]
        if dest in ("%rsp", "%esp", "%rsi", "%esi"):
            raise ValueError("changed stack or output base")
        if op in ("lea", "nopw"):
            continue
        if "(" in asm:
            accesses.append(asm)
        # Inventory for the pinned leaf: no calls, implicit string operations,
        # unclassified control transfers or implicit stack accesses.
        if op not in allowed:
            raise ValueError(f"unclassified instruction {asm}")
        if base + 0x20 <= pc < base + 0x64 and asm.split(",")[-1] in ("%rdx", "%edx", "%rax", "%eax"):
            raise ValueError("unexpected loop cursor write")
    if accesses != ["cmp %edi,(%rax)", "mov %r9d,-0x8(%rsp)", "mov -0x8(%rsp),%r9d",
                 "movdqu 0x8(%rax),%xmm1", "mov 0x4(%rax),%ecx", "mov %eax,-0x4(%rsp)",
                 "mov -0x4(%rsp),%edi", "movups %xmm1,(%rsi)"]:
        raise ValueError("different explicit data accesses")
    caller = instructions(binary, "22verified_normalization9normalize", "T")
    if padded:
        batch = instructions(binary, "19decomposition_batch8scan_all", "t")
        entry = min(batch)
        cursor = block(batch, entry, """push %r14
push %rbx
push %rax
mov %rdi,%rbx
add $0x8,%rbx
mov $0xc78,%r14d""")
        cursor, align = batch[cursor]
        if not re.fullmatch(r"(?:data16 |cs )*nopw 0x0\(%rax,%rax,1\)", align):
            raise ValueError("different batch alignment")
        end = block(batch, cursor, f"""mov -0x8(%rbx),%edi
mov %rbx,%rsi
call {base:x}
mov %eax,-0x4(%rbx)
add $0x18,%rbx
add $0xffffffffffffffe8,%r14
jne {cursor:x}
add $0x8,%rsp
pop %rbx
pop %r14
ret""")
        if end != batch[max(batch)][0]:
            raise ValueError("incomplete batch loop check")
        if byte_slots:
            check_pack(binary, caller, entry, False)
            return
        root = min(caller)
        block(caller, root+0x24, f"cmp $0x86,%rdx\nmov %rcx,(%rsp)\njae {root+0x13d:x}")
        for offset in (0x344, 0x837):
            block(caller, root+offset, f"call {entry:x}")
    elif sum(asm == f"call {base:x}" for _, asm in caller.values()) != 1:
        raise ValueError("different normalization call site")


def compare_encoder(binary, previous, *, padded=False, formatted=False):
    if digest(previous.read_bytes()) != ALIGNED_ENCODER:
        raise ValueError("different reference encoder")
    prompts = ["", "ß", "Ω", "각", "가", "e\u0301", "\u1f82", "Привет!", "界"*21, "a"*64]
    if padded:
        prompts.extend("a"*size for size in range(1, 64))
        prompts.extend(["\0", "a\0b", "😀"*16, "\u0390"*32, "\U0001d160"*16])
    for prompt in prompts:
        def encoded(path):
            return subprocess.run([path], input=prompt.encode(), capture_output=True, check=True).stdout
        body = encoded(binary)
        if not any(body) or body != encoded(previous):
            raise ValueError("encoded request differs on a bounded prompt")


    if formatted:
        for malformed in (b"a"*65, b"\xff", b"\xe2\x82", b"\xc0\x80"):
            old, new = (subprocess.check_output([exe], input=malformed) for exe in (previous, binary))
            if not old or new != old or any(new):
                raise ValueError("changed refusal before prompt formatting")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("client", "helper", "previous_helper"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--pad-decomposition", action="store_true")
    parser.add_argument("--byte-slots", action="store_true")
    parser.add_argument("--borrowed-template", action="store_true")
    parser.add_argument("--formatted-input", action="store_true")
    args = parser.parse_args()
    borrowed = args.borrowed_template or args.formatted_input
    byte_slots = args.byte_slots or borrowed
    padded = args.pad_decomposition or byte_slots
    client, helper = (BATCH_CLIENT, BATCH_HELPER) if padded else (CLIENT, HELPER)
    if args.byte_slots:
        client, helper = BYTE_CLIENT, BYTE_HELPER
    if args.borrowed_template:
        client, helper = BORROWED_CLIENT, BORROWED_HELPER
    if args.formatted_input:
        client, helper = FORMATTED_CLIENT, FORMATTED_HELPER
    check(args.client, client, padded=padded, byte_slots=byte_slots, borrowed=borrowed, formatted=args.formatted_input)
    check(args.helper, helper, padded=padded, byte_slots=byte_slots, borrowed=borrowed, formatted=args.formatted_input)
    compare_encoder(args.helper, args.previous_helper, padded=padded, formatted=args.formatted_input)
    print("both linked kernels and bounded encoder outputs matched")
