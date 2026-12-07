"""Check the public Unicode-category precomputation in the two enrolled binaries."""
import argparse
from pathlib import Path
import re

from check_byte_tokenizer_native import check_tokens
from check_bpe_workspace import instruction_count
from check_cache import instructions
from check_composition_native import addresses, transfers
from check_decomposition_native import compare_encoder
from check_wipe import block
from check_record_address_flow import audit
from compare_response_decoder import Image, digest

CLIENT = "b7206b1bb6cb8d5f4e553409ec09d46c7c106645213fd2093f3efb42417ed682"
HELPER = "57331b91779a391a16255cdaaffb13eed6e1f229c96c1018cad51c60844971e9"
TABLES = [
    (0xa9, 677, "fc823051ccd84f636b863e48781554319f3133f9dc91cf1a8901958bd2b29bfe"),
    (0xc6, 144, "f8ed666282ef0130aaf54d764f8746814c913f94b1d8916a30a75acc758fb89a"),
    (0xe4, 10, "e4881dd20399b9a2ec0f4114353958533fd61c17ff04ee2cb6fe391f1c3101ea"),
]


def check(path, checksum, *, fixed_record=False):
    image = Image(path, checksum)

    def code(suffix):
        name, = [n for n in image.functions if re.search(suffix+r"(?:\.llvm\.[0-9]+)?$", n)]
        return instructions(path,name,image.functions[name])

    f = check_category_kernels(image, code)
    join = code("13byte_emission15encode_composed")
    j = min(join)
    caller = code("15encode_selected")
    block(caller,min(caller)+0x48c,f"""mov $0x105,%r9d
mov %r13,%rdi
mov %rbx,%rsi
mov %rbp,%rdx
mov %rax,%rcx
mov 0xd0(%rsp),%r8
call {j:x}""")
    if fixed_record:
        block(join, j+0x3e, "mov %r9,%r15\nmov %r8,%r13")
        block(join, j+0x81, f"mov %r13,%rdi\nmov %r15,%rsi\nmov %r12,%rdx\ncall {f:x}")
        return
    block(join,j+0x58,f"mov %rbp,%rdi\nmov %r12,%rsi\nlea 0x30(%rsp),%rdx\ncall {f:x}")
    token = min(code("14byte_tokenizer6encode"))
    block(join,j+0xb1,f"call {token:x}\nmov $0x828,%edx\nmov %r12,%rdi\nxor %esi,%esi")
    # Initialization and cleanup target the same fixed-size memory routine.
    def target(pc):
        end, asm = join[j+pc]
        disp = re.fullmatch(r"call \*(-?0x[0-9a-f]+)\(%rip\)",asm)
        return end+int(disp[1],16)
    if target(0x52) != target(0xc0):
        raise ValueError("different cache cleanup target")


def check_category_kernels(image, code):
    fill = code("14category_cache4fill")
    cls = code("14category_cache8classify")
    search = code("14category_cache6search")
    f,c,s = min(fill),min(cls),min(search)
    # The first argument is the normalized allocation, the second its public
    # capacity. The private UTF-8 prefix length is absent from the fill call.
    block(fill,f+9,f"""mov %rdx,%r14
mov %rsi,%rbx
mov %rdi,%r15
xor %r13d,%r13d
jmp {f+0x3b:x}""")
    block(fill,f+0x20,f"""xor %edi,%edi
or %ecx,%edi
or %edx,%edi
call {c:x}
mov %rax,(%r14,%r13,8)
mov %r12,%r13
cmp $0x105,%r12
je {f+0xac:x}
cmp %rbx,%r13
je {f+0xb6:x}
movzbl (%r15,%r13,1),%ecx
xor %edx,%edx
mov $0x105,%r12d
cmp $0x104,%r13
je {f+0x20:x}
lea 0x1(%r13),%r12
cmp %rbx,%r12
jae {f+0xc9:x}
movzbl 0x1(%r15,%r13,1),%edi
shl $0x8,%edi
cmp $0x103,%r13
jae {f+0x22:x}
lea 0x2(%r13),%rax
cmp %rbx,%rax
jae {f+0xdc:x}
movzbl 0x2(%r15,%r13,1),%edx
shl $0x10,%edx
cmp $0x102,%r13
jne {f+0x94:x}
mov $0x103,%r12d
jmp {f+0x22:x}
lea 0x3(%r13),%rax
cmp %rbx,%rax
jae {f+0xef:x}
movzbl (%r15,%rax,1),%eax
shl $0x18,%eax
or %eax,%edx
jmp {f+0x22:x}""")
    if transfers(cls,c,max(cls)+1) != [f"call {s:x}"]*3+["ret"] or addresses(cls,c,max(cls)+1):
        raise ValueError("different scalar classification schedule")
    for offset, count, expected in TABLES:
        end,asm = cls[c+offset]
        disp = re.fullmatch(r"lea (-?0x[0-9a-f]+)\(%rip\),%rdi",asm)
        if not disp or digest(image.data(".rodata",end+int(disp[1],16),8*count)) != expected:
            raise ValueError("different category range table")
        block(cls,end,f"""mov $0x{8*count:x},%esi
mov $0x{count:x},%r8d
mov %ebx,%edx
xor %ecx,%ecx
call {s:x}""")

    block(search,s+0xe,f"""mov %r8,%rbx
sub %rcx,%rbx
jne {s+0x1d:x}
xor %eax,%eax
jmp {s+0x127:x}
shr $1,%rbx
add %rcx,%rbx
lea 0x0(,%rbx,8),%rax""")
    # The eight range guards compare public 8*mid + byte to the table size.
    if transfers(search,s+0x2b,s+0x136) != [f"jae {s+0x136+16*i:x}" for i in range(8)]+[
        f"call {s:x}", f"call {s:x}", "ret"]:
        raise ValueError("different subtree traversal")
    byte_registers = ("rax","r9","r11","r12","r10","r15","rbp","r8")
    pc = s+0x2b
    for i, reg in enumerate(byte_registers):
        if i==7:
            pc = block(search,pc,"mov %r8,0x10(%rsp)")
        if i:
            pc = block(search,pc,f"lea {i:#x}(%rax),%{reg}")
        pc = block(search,pc,f"cmp %rsi,%{reg}\njae {s+0x136+16*i:x}")
    assert pc == s+0x94
    block(search,s+0xe5,f"""mov %rdi,%r15
mov %rsi,%r12
mov %edx,%ebp
mov %rbx,%r8
call {s:x}
mov %al,0xf(%rsp)
inc %rbx
mov %r15,%rdi
mov %r12,%rsi
mov %ebp,%edx
mov %rbx,%rcx
mov 0x10(%rsp),%r8
call {s:x}""")
    row_reads = [asm for pc,(_,asm) in search.items() if s+0x94<=pc<s+0xd0 and "(" in asm]
    if row_reads != [f"movzbl (%rdi,%{i},1),%{v}" for i,v in
                     zip(("rax","r9","r11","r12","r10","r15","rbp","r8"),
                         ("eax","r14d","r9d","r11d","eax","r13d","r9d","r8d"))]:
        raise ValueError("different category row reads")
    # Every nonempty recursive interval has mid < count. The greatest
    # byte read is 8*mid+7 < 8*count, including the single-row case.
    signatures = {s:{"rdi","rsi","rcx","r8"}, c:set()}
    audit(image,search,signatures[s],signatures,stop=0x136,
          failure_exits=range(0x146,0x1a7,0x10))
    audit(image,cls,set(),signatures)
    # The caller supplies the full 261-byte allocation and each slot is
    # visited in order. The four checked bounds failures are unreachable.
    audit(image,fill,{"rdi","rsi","rdx"},signatures,stop=0xb6,
          failure_exits=(0xc9,0xdc,0xef))
    # A table read indexed by the private scalar must be rejected even when
    # every branch and the number of memory accesses stay the same.
    changed = search.copy()
    pc = s+0x94
    block(search,pc,"movzbl (%rdi,%rax,1),%eax")
    changed[pc] = search[pc][0], "movzbl (%rdi,%rdx,1),%eax"
    try:
        audit(image,changed,signatures[s],signatures,stop=0x136,
              failure_exits=range(0x146,0x1a7,0x10))
    except ValueError as error:
        if "data address can differ" not in str(error):
            raise
    else:
        raise AssertionError("accepted a category table address indexed by the private scalar")
    return f


def category_instructions(code):
    fill = code("14category_cache4fill")
    classify = code("14category_cache8classify")
    search = code("14category_cache6search")
    leaf = instruction_count(search,{0x14:(0,1)}, {})
    guards = dict.fromkeys((0x2e,0x3b,0x48,0x55,0x62,0x6f,0x7c,0x8e),(0,1))
    guards[0x14] = (1,1)
    inner = instruction_count(search,guards,{min(search):0})
    # Each table row is visited once and creates two child intervals.
    per_scalar = instruction_count(classify,{}, {min(search):0}) + sum(
        n*inner+(n+1)*leaf for _,n,_ in TABLES)
    return instruction_count(fill,{
        0x39:(1,261),0x3e:(0,261),0x54:(1,261),0x5d:(0,260),
        0x6f:(1,260),0x78:(0,259),0x8a:(258,259),0x9b:(0,258)
    },{min(classify):per_scalar},take_last=(0x39,0x54,0x6f))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for field in ("client","helper","previous_helper"):
        parser.add_argument(field,type=Path)
    args = parser.parse_args()
    check(args.client,CLIENT)
    check(args.helper,HELPER)
    compare_encoder(args.helper,args.previous_helper,padded=True,formatted=True)
    check_tokens(args.helper,args.previous_helper)
    print("both public category traversals and bounded tokenizer controls matched")
