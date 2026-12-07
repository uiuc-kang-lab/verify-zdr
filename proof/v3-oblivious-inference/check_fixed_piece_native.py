"""Check the per-piece traversal in the pinned client and encoder."""
import argparse
from pathlib import Path
import re
import struct

from check_byte_tokenizer_native import check_tokens
from check_cache import instructions
from check_composition_native import transfers
from check_decomposition_native import compare_encoder
from check_wipe import block
from compare_response_decoder import Image

CLIENT = "881353a972dcce3ad46d6f3e4c4262032a20f886c908bdfb8a39fc2015ac4a74"
HELPER = "de9ee9860954fcb77060750186f7ac943cce28adc1eb6873f4a782046e2448cc"


BUDGET_CLIENT = "8e8d1594bf0548adf892bd2dbe84423e518a14d1ec1a094f302679b01a2b6b49"
BUDGET_ENCODER = "bf8fc1fcd05f6ac54d8bd20490f315b3c9b9031b319c6eaef9444e5f7bf36eb1"


def check(path, checksum, *, budget=False):
    image = Image(path, checksum)

    def code(suffix):
        name, = [n for n in image.functions if re.search(suffix + r"(?:\.llvm\.[0-9]+)?$", n)]
        return instructions(path, name, image.functions[name])

    def flow(body):
        return transfers(body, min(body), max(body) + 1)

    gather = code("11fixed_pieceNt.*4Full2at")
    scan = code("11fixed_piece4scan")
    length = code("11fixed_piece14charged_length" if budget else "11fixed_piece6length")
    encoder = code("14byte_tokenizer6encode")
    g, s, p = min(gather), min(scan), min(length)
    assert f"call {p:x}" in flow(encoder)
    assert flow(length) == [f"call {g:x}"] * 3 + [f"call {s:x}"] * 4 + ["ret"]
    assert flow(gather) == [f"jne {g+0x30:x}", "ret"]
    block(gather, g+0x2e, "xor %ebx,%ebx")
    block(gather, g+0x41, "mov (%rdi,%rbx,8),%r14")
    block(gather, g+0xd2, "inc %rbx\ncmp $0x105,%rbx")
    assert flow(scan) == ["jmp *%rsi", f"je {s+0x17f:x}", "jmp *%rsi",
                          f"jmp {s+0x80:x}", f"jmp {s+0x80:x}", "ret"]
    block(scan, s+0x20, "xor %r12d,%r12d\nmov (%r8,%r12,8),%ebx")
    block(scan, s+0x10f, f"inc %r14\ncmp $0x105,%r14\nje {s+0x17f:x}\nmov (%r8,%r14,8),%ebx")
    # ECX selects the public scan kind, unchanged across rows in EDX.
    block(scan, s+0x54, "movzbl %cl,%edx")
    block(scan, s+0x14d, "movslq (%r9,%rdx,4),%rsi\nadd %r9,%rsi\njmp *%rsi")
    end, asm = scan[s+0x57]
    disp = re.fullmatch(r"lea (-?0x[0-9a-f]+)\(%rip\),%r9", asm)
    table = end + int(disp[1], 16)
    jumps = struct.unpack("<4i", image.data(".rodata", table, 16))
    assert all(table + delta in scan for delta in jumps)
    setups = []
    previous = None
    for _, asm in length.values():
        if asm == f"call {s:x}":
            setups.append(previous)
        previous = asm
    assert setups == ["xor %ecx,%ecx"] + [f"mov ${k:#x},%ecx" for k in range(1, 4)]

    if budget:
        from check_timed_poll import dominates
        drain = code("11fixed_piece5drain")
        join = code("13byte_emission15encode_composed")
        d, j, e = map(min, (drain, join, encoder))
        block(length, p+0x1d, "decq (%rsi)")
        block(encoder, e+0x11, "mov %r9,0xa0(%rsp)")
        block(encoder, e+0x28f, f"mov 0xa0(%rsp),%rsi\ncall {p:x}")
        assert flow(encoder).count(f"call {p:x}") == 1
        assert flow(drain) == [f"je {d+0x3f:x}", f"call {p:x}", f"jne {d+0x20:x}", "ret"]
        block(drain, d, f"cmpq $0x0,(%rsi)\nje {d+0x3f:x}")
        block(drain, d+0xf, "mov %rsi,%rbx\nmov %rdi,%r14")
        block(drain, d+0x20, f"mov %r14,%rdi\nmov %rbx,%rsi\ncall {p:x}\nmov %rax,0x8(%rsp)\ncmpq $0x0,(%rbx)\njne {d+0x20:x}")
        block(join, j+0x1fd, "movq $0x105,0x28(%rsp)")
        block(join, j+0x223, "lea 0x28(%rsp),%r9")
        block(join, j+0x257, f"call {e:x}\nadd $0x30,%rsp\nmov %r15,%rdi\nlea 0x28(%rsp),%rsi\ncall {d:x}")
        returns = [pc for pc, (_, asm) in join.items() if asm == "ret"]
        assert returns == [j+0x331]
        for offset in (0x1fd, 0x223, 0x257, 0x268):
            pc = j+offset
            dominates(join, returns[0], (pc,join[pc][0]))
        assert piece_instruction_count(image, code, budget=True) == 97_994
        check_output_copy(code("13bpe_neighbors12write_result"))


def check_output_copy(body):
    from check_bpe_workspace import instruction_count
    base = min(body)
    block(body, base, f"""cmp %r8,%rsi
cmovae %r8,%rsi
cmp $0x105,%rsi
mov $0x105,%eax
cmovb %rsi,%rax
test %rsi,%rsi
je {base+0x7b:x}""")
    block(body, base+0x40, "mov %sil,-0x9(%rsp)")
    block(body, base+0x71, f"inc %r8\ncmp %r8,%rax\njne {base+0x40:x}")
    assert transfers(body, base, max(body)+1) == [f"je {base+0x7b:x}", f"jne {base+0x40:x}", "ret"]
    assert instruction_count(body, {0x1a: (1, 1)}, {}) == 8
    for n in range(1, 262):
        count = instruction_count(body, {0x1a: (0, 1), 0x77: (n-1, n)}, {})
        assert count == 18 + 16*n, (n, count)


def piece_instruction_count(image, code, *, budget=False):
    """Count all three gathers and each of the four public scan modes."""
    from check_bpe_workspace import instruction_count
    gather = code("11fixed_pieceNt.*4Full2at")
    scan = code("11fixed_piece4scan")
    length = code("11fixed_piece14charged_length" if budget else "11fixed_piece6length")
    s = min(scan)
    following, lea = scan[s + 0x57]
    displacement, = re.findall(r"(-?0x[0-9a-f]+)\(%rip\)", lea)
    table = following + int(displacement, 16)
    targets = struct.unpack("<4i", image.data(".rodata", table, 16))
    total = instruction_count(length, {}, {min(gather): instruction_count(gather, {0xdc: (260, 261)}, {}), s: 0})
    for relative in targets:
        # Both indirect jumps select the same public scan mode.
        mode = dict(scan)
        for offset in (0x71, 0x154):
            end, jump = mode[s + offset]
            assert jump == "jmp *%rsi"
            mode[s + offset] = (end, f"jmp {table + relative:x}")
        total += instruction_count(mode, {0x119: (1, 261)}, {}, take_last=(0x119,))
    return total


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for field in ("client", "helper", "previous_helper"):
        parser.add_argument(field, type=Path)
    parser.add_argument("--piece-budget", action="store_true")
    args = parser.parse_args()
    check(args.client, BUDGET_CLIENT if args.piece_budget else CLIENT, budget=args.piece_budget)
    check(args.helper, BUDGET_ENCODER if args.piece_budget else HELPER, budget=args.piece_budget)
    compare_encoder(args.helper, args.previous_helper, padded=True, formatted=True)
    check_tokens(args.helper, args.previous_helper)
    print("both native piece traversals and tokenizer controls matched")
