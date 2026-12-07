"""Check the staged added-token recognizer and compare complete request records."""
import argparse
from pathlib import Path
import re
import struct
import subprocess

from check_added_recognizer_values import check as check_recognizer_values
from check_byte_tokenizer_native import check_tokens
from check_cache import instructions
from check_composition_native import addresses, transfers
from check_decomposition_native import compare_encoder
from check_wipe import block
from compare_response_decoder import Image

CLIENT = "8ec4b8cf5462f24517767277980c846834ced84801f3afb26a893bee188787d9"
HELPER = "09133b7b94bff57f90fbd07d5715308ccf70dcb2a2fc266ddd6aed1addb7ce7a"


def check(path, checksum, *, precomputed=False, scheduled=False):
    image = Image(path, checksum)

    def code(suffix):
        name, = [n for n in image.functions if n.endswith(suffix)]
        return instructions(path, name, image.functions[name])

    a = check_added_kernels(image, code)
    encoder = code("14byte_tokenizer6encode")
    direct_calls = transfers(encoder,min(encoder),max(encoder)+1).count(f"call {a:x}")
    assert direct_calls == (0 if precomputed else 2)
    if precomputed:
        check_positions(code, a, encoder, scheduled)


def check_added_kernels(image, code):
    def reference(body, offset):
        end, asm = body[min(body)+offset]
        disp = re.search(r"(-?0x[0-9a-f]+)\(%rip\)", asm)
        return end + int(disp[1], 16)

    window = code("11fixed_added6window")
    matches = code("11fixed_added7matches")
    added = code("11fixed_added8added_at")
    w, m, a = min(window), min(matches), min(added)
    # Fixed memcpy and backing width. The unrolled shift stages use only
    # constant displacements or a public pair counter based at RBX.
    end, = (nxt for nxt, op in window.values() if op == "ret")
    block(window,w+7,f"cmp $0x105,%rsi\njne {end:x}")
    def conditional_guards(body):
        rows = [asm for _, asm in body.values()]
        return [rows[i-1] for i, asm in enumerate(rows)
                if asm.startswith("j") and not asm.startswith("jmp")]
    assert all(re.fullmatch(r"cmp \$0x[0-9a-f]+,%rax|cmp \$0x105,%rsi", guard)
               for guard in conditional_guards(window))
    indexed = {x for x in addresses(window,w,max(window)+1) if "," in x}
    assert indexed == {"%rbx,%rax,1"}
    # Token length is RCX. The vector and tail loops derive their counters
    # from that public length. Byte equality is reduced without early exit.
    assert all(re.fullmatch(r"cmp \$0x[0-9a-f]+,%[er]ax|cmp \$0x[0-9a-f]+,%rcx|"
                            r"cmp %rax,%rcx|test \$0x1c,%cl|cmp %r9,%rax", guard)
               for guard in conditional_guards(matches))
    block(matches,m+0x26f,"cmp %rsi,%rcx\nsetbe %al\nsete %dl\ncmpb $0xc0,(%rdi,%rcx,1)")

    calls = transfers(added,a,max(added)+1)
    assert calls[0].startswith("call *") and calls[-2].startswith("call *")
    assert calls[1:-2] == [f"call {w:x}",f"jmp {a+0x99:x}",f"call {m:x}",
                            f"jbe {a+0xbd:x}",f"je {a+0x60:x}",f"jmp {a+0x86:x}"]
    assert calls[-1] == "ret" and reference(added,0x2e)==reference(added,0xcc)
    block(added,a+0x7d,"test %al,%al\ncmovne %ebp,%ebx\ncmovne %r12,%r13")
    block(added,a+0xbd,"mov $0x106,%edx\nlea 0x12(%rsp),%r15\nmov %r15,%rdi\nxor %esi,%esi")
    # Bind the 26 offset pairs and their 340 literal bytes to the public model.
    model = Path(__file__).resolve().parents[2] / "models/tokenizer"
    offsets = (model / "offsets.bin").read_bytes()[-27*4:]
    first, *_, last = struct.unpack("<27I", offsets)
    assert image.data(".rodata",reference(added,0x53)+151643*4,len(offsets)) == offsets
    assert last-first==340
    assert image.data(".rodata",reference(added,0x63)+first,340) == (model/"bytes.bin").read_bytes()[first:last]
    check_recognizer_values(image, window, matches, offsets)
    return a


def check_positions(code, added, encoder, scheduled):
    fill = code("15added_positions4fill")
    join = code("13byte_emission15encode_composed")
    check_fill(fill, added)
    f, j = min(fill), min(join)
    if scheduled:
        check_schedule(code, fill, join, encoder)
        return
    lookup = code("15added_positions6lookup")
    q = min(lookup)
    assert transfers(lookup,q,max(lookup)+1)==[f"jb {q+0x20:x}","ret"]
    block(lookup,q+7,"add $0x1048,%rsi\nxor %r9d,%r9d\nmov $0x104,%edi")
    block(lookup,q+0x87,f"add $0xfffffffffffffff0,%rsi\nadd $0xffffffffffffffff,%rdi\njb {q+0x20:x}")
    assert addresses(lookup,q+0x20,q+0x91).count("%rsi")==2
    assert set(addresses(lookup,q+0x20,q+0x91))=={"%rsi","%rsp"}
    assert transfers(encoder,min(encoder),max(encoder)+1).count(f"call {q:x}")==1
    assert transfers(join,j+0x123,j+0x14f)==[f"call {f:x}",f"call {min(encoder):x}"]
    # Three 16-byte entries per iteration. Both initialization and cleanup
    # write every ID and every length, including on a tokenizer error return.
    for offset in (0xd0,0x160):
        block(join,j+offset,f"""movl $0x0,0x28(%rsp,%rax,1)
movq $0x0,0x30(%rsp,%rax,1)
movl $0x0,0x38(%rsp,%rax,1)
movq $0x0,0x40(%rsp,%rax,1)
movl $0x0,0x48(%rsp,%rax,1)
movq $0x0,0x50(%rsp,%rax,1)
add $0x30,%rax
cmp $0x1078,%rax
jne {j+offset:x}""")


def check_fill(fill, added):
    f = min(fill)
    block(fill,f+0x1b,"xor %r13d,%r13d")
    assert transfers(fill,f,f+0x90)==[f"je {f+0x90:x}",f"call {added:x}",f"jne {f+0x30:x}","ret"]
    block(fill,f+0x30,f"""cmp %r13,%rbx
je {f+0x90:x}
cmp %rbp,%r13
setb %al
cmpb $0x3c,(%r12,%r13,1)
sete %cl""")
    block(fill,f+0x5f,f"""mov %r13,%rdx
call {added:x}
mov %eax,-0x8(%r14)
mov %rdx,(%r14)
inc %r13
dec %r15
add $0x10,%r14
cmp $0x105,%r13
jne {f+0x30:x}""")


def check_schedule(code, fill, join, encoder):
    build = code("16segment_schedule5build")
    read = code("16segment_schedule4read")
    drain = code("16segment_schedule5drain")
    b, r, d, j, e = map(min, (build, read, drain, join, encoder))
    check_build(build)
    block(read,r+1,f"cmp $0x104,%rsi\nja {r+0x1b:x}\nmov (%rdi,%rsi,8),%rax")
    block(drain,d+0x20,f"""mov %r14,%rdi
mov %rbx,%rsi
call {r:x}
inc %rbx
cmp $0x105,%rbx
jne {d+0x20:x}""")
    # Optimized driver has a first-entry path, the current-position loop,
    # an empty-input loop and two ordinary error paths draining from RBP.
    block(encoder,e+0xb9,f"mov %r13,%rdi\nmov %rbp,%rsi\ncall {r:x}\ninc %rbp")
    block(encoder,e+0x340,f"mov %r13,%rdi\nmov %rbp,%rsi\ncall {r:x}\ninc %rbp\ncmp $0x105,%rbp")
    block(encoder,e+0x459,f"mov %r13,%rdi\nxor %esi,%esi\ncall {r:x}")
    assert transfers(encoder,e,max(encoder)+1).count(f"call {d:x}")==2
    assert transfers(encoder,e,max(encoder)+1).count(f"call {r:x}")==3
    block(join,j+0x133,f"call {min(fill):x}")
    block(join,j+0x159,f"call {b:x}")
    block(join,j+0x1d3,f"call {e:x}")
    block(join,j+0x1df,"mov $0x828,%edx\nmov %r14,%rdi\nxor %esi,%esi\ncall *%r15")


def check_build(build):
    b = min(build)
    block(build,b,"add $0x1048,%rdi\nmov $0x104,%eax")
    block(build,b+0x20,"""mov -0x8(%rdi),%r8d
mov (%rdi),%r9
mov %r8d,(%rdx,%rax,8)
mov %r9w,0x4(%rdx,%rax,8)
mov %si,0x6(%rdx,%rax,8)""")
    block(build,b+0x55,f"add $0xfffffffffffffff0,%rdi\nadd $0xffffffffffffffff,%rax\njb {b+0x20:x}\nret")
    assert transfers(build,b,max(build)+1)==[f"jb {b+0x20:x}","ret"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for field in ("client", "helper", "previous_helper"):
        parser.add_argument(field, type=Path)
    profile = parser.add_mutually_exclusive_group()
    profile.add_argument("--added-positions", action="store_true")
    profile.add_argument("--segment-schedule", action="store_true")
    args = parser.parse_args()
    if args.added_positions:
        CLIENT = "787a676bfd6b3a2d70ad4df39ce22b3f96fa24dc7d6df3f0719cebdaa5c185c8"
        HELPER = "2726650406e79491322bf867d81ad4c256bb08958bb146466dbb23079b646670"
    if args.segment_schedule:
        CLIENT = "d8a3cdc8e5c204d6b5ad2041ab1bf64e576f6a317453e06828ece6fa72a1c057"
        HELPER = "88807d1ae74a21054cd03f0c0738973c74f7d87f6c1bed0d362bec8afe6fe663"
    precomputed = args.added_positions or args.segment_schedule
    check(args.client, CLIENT, precomputed=precomputed, scheduled=args.segment_schedule)
    check(args.helper, HELPER, precomputed=precomputed, scheduled=args.segment_schedule)
    check_tokens(args.helper, args.previous_helper)
    for prompt in (b"<"*64, b"a"*54+b"<|im_end|>", b"a"*55+b"<|im_end|",
                   "<|im_end😀|><|im_start|>".encode(), b"<|im_end|><|im_end|>"):
        actual, reference = (subprocess.check_output([exe], input=prompt)
                             for exe in (args.helper,args.previous_helper))
        if not any(reference) or actual!=reference:
            raise ValueError(f"added-token boundary mismatch on {prompt!r}")
    compare_encoder(args.helper, args.previous_helper, padded=True, formatted=True)
    print("both native added-token recognizers and complete request controls matched")
