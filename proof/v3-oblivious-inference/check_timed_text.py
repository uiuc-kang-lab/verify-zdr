"""Transfer the verified decoder and private write loop to the timed client."""
import argparse
import hashlib
from pathlib import Path
import re
import struct

from check_cache import instructions
from check_wipe import block
from check_client_receipt import check as receipt
from check_sqrt import disassemble, output
from check_text_value import check as text_value
from compare_stack_wipe import relocations, rodata, symbols
from development_profiles import REPLY_CLOSE_CLIENT, TIMED_REQUEST_CLIENT


def view(path):
    names = symbols(path)
    slots = relocations(path)
    base, data = rodata(path)
    tables = Path(__file__).resolve().parents[2] / "models/tokenizer"
    indirect = dict((int(a, 16), int(b, 16)) for a, b in re.findall(
        r"^([0-9a-f]+)\s+\S+\s+R_X86_64_IRELATIVE\s+([0-9a-f]+)$",
        output("readelf", "-Wr", path), re.M))
    memset, = re.findall(r"^([0-9a-f]+) i memset$", output("nm", "-n", path), re.M)
    release, = [s for s in names.values() if "12nitro_client16release_response" in s]
    result = []
    for suffix, kind in (("11TextDecoder4push", "T"), ("15verified_decode6decode", "T"), (release, "t")):
        start, end, body = disassemble(path, suffix, kind_expected=kind)
        for pc, (nxt, asm) in body.items():
            instruction, _, comment = asm.partition("#")
            op, *rest = instruction.split(maxsplit=1)
            args = rest[0].split(" <")[0].strip() if rest else ""
            at = pc - start
            ref = None
            if "(%rip)" in args:
                displacement, = re.findall(r"(-?0x[0-9a-f]+)\(%rip\)", args)
                target = nxt + int(displacement, 16)
                if target != int(comment.split()[0], 16):
                    raise ValueError("inconsistent disassembly")
                args = args.replace(displacement + "(%rip)", "REF")
                pos = target - base
                if suffix == "11TextDecoder4push" and at in (0x5e, 0xc0):
                    file = "offsets.bin" if at == 0x5e else "bytes.bin"
                    expected = (tables / file).read_bytes()
                    if pos < 0 or data[pos:pos+len(expected)] != expected:
                        raise ValueError("different tokenizer table " + file)
                    ref = file
                elif (suffix, at) == ("11TextDecoder4push", 0x131) or (suffix == release and at == 0xbe):
                    count = 4 if suffix == release else 21
                    if not 0 <= pos <= len(data) - 4 * count:
                        raise ValueError("invalid dispatch table")
                    ref = tuple(target + offset - start for offset in
                                struct.unpack_from(f"<{count}i", data, pos))
                    if any(start + dest not in body for dest in ref):
                        raise ValueError("invalid dispatch destination")
                elif suffix == release and at in (5, 0x182):
                    size = 41 if at == 5 else 33
                    if not 0 <= pos <= len(data) - size:
                        raise ValueError("invalid error text")
                    ref = data[pos:pos+size]
                elif ((suffix == "11TextDecoder4push" and at in (0x3ce, 0x3de))
                      or (suffix == "15verified_decode6decode" and at in (0x16d, 0x183))):
                    # Panic metadata only, on paths excluded by the base proof.
                    ref = "panic location"
                elif target in slots:
                    ref = names[slots[target]]
                elif indirect.get(target) == int(memset, 16):
                    ref = "memset IFUNC"
                else:
                    raise ValueError(f"unidentified reference at {pc:x}")
            elif (op.startswith("j") or op == "call") and not args.startswith("*"):
                dest = int(args, 16)
                if dest not in body:
                    raise ValueError("unexpected external branch")
                args = str(dest - start)
            result.append((at, nxt-pc, op, args, ref))
    return result


def check_drop_calls(path, names, slots):
    dealloc = slots[0x9d6aa0]
    if not names[dealloc].endswith("___rust_dealloc"):
        raise ValueError("wrong Rust deallocator")
    block(instructions(path, names[dealloc], "T"), dealloc, "jmp 871c50")
    block(instructions(path, names[0x871c50], "t"), 0x871c50, "jmp *0x16559a(%rip)")
    if names[slots[0x871c56 + 0x16559a]] not in ("free", "__free", "__libc_free"):
        raise ValueError("deallocation must tail-call libc free")
    for entry in (0x5b0250, 0x5b0370):
        body = instructions(path, names[entry], "t")
        # Track r13 across each reachable edge. The vector destructor
        # keeps its deallocator here across calls (SysV callee-saved).
        pending = [(entry, False)]
        seen = set()
        while pending:
            pc, loaded = pending.pop()
            if (pc, loaded) in seen:
                continue
            seen.add((pc, loaded))
            end, asm = body[pc]
            op, _, arg = asm.partition(" ")
            slot = re.fullmatch(r"\*0x([0-9a-f]+)\(%rip\)", arg)
            if op == "ret":
                continue
            if op in ("call", "jmp") and arg.startswith("*"):
                if not ((arg == "*%r13" and loaded) or
                        (slot and slots[end + int(slot[1], 16)] == dealloc)):
                    raise ValueError(f"unexpected destructor transfer {asm}")
                if op == "jmp":
                    continue
            elif op in ("je", "jmp"):
                pending.append((int(arg, 16), loaded))
                if op == "jmp":
                    continue
            elif op in ("push", "pop", "mov", "test", "lea", "add", "dec", "shl"):
                if op not in ("push", "test") and arg.split(",")[-1] in ("%r13", "%r13d", "%r13w", "%r13b"):
                    loaded = asm == "mov 0x42682c(%rip),%r13" and slots[end + 0x42682c] == dealloc
            else:
                raise ValueError(f"unexpected destructor instruction {asm}")
            pending.append((end, loaded))


def final_answer_write(path):
    names = symbols(path)
    slots = relocations(path)
    writer = instructions(path, names[0x5aecf0], "t")
    # rbx is the length, rbp is the offset. A positive full write returns
    # rdx = r13 = rbx - rbp, so the updated offset equals the length.
    block(writer, 0x5aed8e, """mov %rbx,%r13
sub %rbp,%r13
lea (%r12,%rbp,1),%rsi
mov %r15,%rdi
mov %r13,%rdx
call *%r14
cmp $0x1,%rax
jne 5aedd0""")
    block(writer, 0x5aedd0, """cmp %rdx,%r13
jb 5aee72
test %rdx,%rdx
je 5aee8e
add %rdx,%rbp
cmp %rbx,%rbp
jb 5aed8e
jmp 5aee51""")
    block(writer, 0x5aee51, """xor %edx,%edx
mov 0x8(%rsp),%edi
mov %rdx,%rbx
call *0x427c00(%rip)
mov %rbx,%rax
add $0x28,%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
ret""")
    if names[slots[0x5aee60 + 0x427c00]] not in ("__libc_close", "__close"):
        raise ValueError("writer cleanup must close its descriptor")
    main = instructions(path, "12nitro_client4main", "t")
    block(main, 0x5b2d46, """call 5aecf0
test %rax,%rax
je 5b2ec3""")
    block(main, 0x5b2638, """add $0xb68,%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
ret""")
    if not ("9drop_glue" in names[0x5b0370] and "12ClientPolicy" in names[0x5b0370]
            and "9drop_glue" in names[0x5b0250] and "3Vec" in names[0x5b0250]
            and "6String" in names[0x5b0250]):
        raise ValueError("unrecognized application cleanup helper")
    check_drop_calls(path, names, slots)
    pc = 0x5b2ec3
    while pc < 0x5b3082:
        end, asm = main[pc]
        op, arg = asm.split(" ", 1)
        if op in ("je", "jne", "jb", "jae", "jmp"):
            if not (0x5b2ec3 <= int(arg, 16) <= 0x5b3082 and int(arg, 16) in main):
                raise ValueError("unexpected cleanup branch")
        elif op == "call" and arg not in ("5b0250", "5b0370"):
            rel = re.fullmatch(r"\*0x([0-9a-f]+)\(%rip\)", arg)
            if not rel or not names[slots[end + int(rel[1], 16)]].endswith("___rust_dealloc"):
                raise ValueError("unexpected cleanup call")
        elif op not in ("call", "add", "and", "cmp", "cmpq", "dec", "inc", "lea",
                        "mov", "movb", "movl", "movq", "test", "xor"):
            raise ValueError(f"unexpected cleanup instruction {asm}")
        pc = end
    block(main, pc, "jmp 5b2638")
    print("full answer write exits through close, application wipes, drops and deallocation")


def check(old, timed, z3):
    for path, digest in ((old, REPLY_CLOSE_CLIENT), (timed, TIMED_REQUEST_CLIENT)):
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError("wrong pinned client")
    final_answer_write(timed)
    before, after = view(old), view(timed)
    if before != after:
        raise ValueError(f"different native loop: {next((p for p in zip(before, after) if p[0] != p[1]), None)}")
    text_value(old, z3)
    receipt(timed, z3)
    print(f"{len(before)} corresponding instructions; exact two-token decoding bound: 256 bytes")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("old", type=Path)
    cli.add_argument("timed", type=Path)
    cli.add_argument("z3", type=Path)
    args = cli.parse_args()
    check(args.old, args.timed, args.z3)
