"""Check the linked integer divider and its five bounded inference call sites."""
import argparse
import hashlib
from pathlib import Path
import re
import struct

from check_cache import instructions
from check_div_value import check as divider
from check_wipe import block
from compare_stack_wipe import relocations, rodata, symbols
from check_sqrt import output

SERVICE = "5e5fbbc341cd1df71aacb02b27dc39f86ab9159ba26a47dc68a3df124d597c5e"


def check(binary, z3):
    if hashlib.sha256(binary.read_bytes()).hexdigest() != SERVICE:
        raise ValueError("different service build")
    divider(binary, z3)
    names = symbols(binary)
    slots = relocations(binary)
    target, = [pc for pc, name in names.items() if name.endswith("11v3_div_bits")]
    base, data = rodata(binary)
    gate = instructions(binary, "7decoderNtB4_7Decoder4step", "T")
    block(gate, 0x48771, """mov $0x241a,%r15d
lea -0x230e(%rip),%rbx
lea -0x20a5(%rip),%r13
data16 cs nopw 0x0(%rax,%rax,1)
mov (%r14,%r15,4),%r12d
lea -0x80000000(%r12),%eax
movd %eax,%xmm0
call *%rbx
addss 0x45ecee(%rip),%xmm0
movd %xmm0,%esi
mov %r12d,%edi
call *%r13
movd %eax,%xmm0
mulss 0x3000(%r14,%r15,4),%xmm0
movss %xmm0,(%r14,%r15,4)
inc %r15
cmp $0x301a,%r15
jne 48790""")
    norm = instructions(binary, "11transformer4norm", "t")
    block(norm, 0x48d9f, """movd %xmm0,%edi
movd %xmm1,%esi
lea -0x26ce(%rip),%rbp
call *%rbp
movd %eax,%xmm0
addss 0x45e6e0(%rip),%xmm0
call *0x580586(%rip)
movd %xmm0,%esi
mov $0x3f800000,%edi
call *%rbp
movd %eax,%xmm0""")
    if not (names[gate[0x48777][0]-0x230e].endswith("12native_float3exp")
            and names[slots[norm[0x48dbc][0]+0x580586]].endswith("4sqrt5sqrtf")):
        raise ValueError("unexpected exponential or square root")
    for address, expected in ((gate[0x487a2][0]+0x45ecee, 1.0),
                              (norm[0x48db4][0]+0x45e6e0, 1e-6)):
        if data[address-base:address-base+4] != struct.pack("<f", expected):
            raise ValueError("different binary32 constant")
    att = instructions(binary, "17decoder_attention3run", "T")
    block(att, 0x4921c, """lea -0x2b43(%rip),%rcx
data16 data16 data16 cs nopw 0x0(%rax,%rax,1)
movss -0xc(%r14,%rax,4),%xmm1
movss -0x8(%r14,%rax,4),%xmm2
mulss -0xc(%r15,%rax,4),%xmm1
mulss -0x8(%r15,%rax,4),%xmm2
addss %xmm1,%xmm0
movss -0x4(%r14,%rax,4),%xmm1
mulss -0x4(%r15,%rax,4),%xmm1
addss %xmm0,%xmm2
movss (%r14,%rax,4),%xmm0
mulss (%r15,%rax,4),%xmm0
addss %xmm2,%xmm1
addss %xmm1,%xmm0
add $0x4,%rax
cmp $0x80,%rax
jne 49230
movd %xmm0,%edi
mov %r8d,%r13d
mov %r8d,%esi
call *%rcx""")
    block(att, 0x49387, """mov 0x0(%r13,%r14,4),%edi
mov 0x8(%rsp),%esi
call *0x58007a(%rip)
mov %eax,0x0(%r13,%r14,4)
inc %r14
cmp %r14,%r12
jne 49387""")
    if {gate[0x4877e][0]-0x20a5, norm[0x48da7][0]-0x26ce, att[0x4921c][0]-0x2b43,
        slots[att[0x49390][0]+0x58007a]} != {target}:
        raise ValueError("unexpected division callee")
    # Inspect the entire text for scalar, packed, AVX and x87 FP divides.
    # This build retains two binary64 operations in serde_json.
    owner = None
    divides = []
    for line in output("objdump", "-dw", binary).splitlines():
        header = re.match(r"^[0-9a-f]+ <(.+)>:$", line)
        if header:
            owner = header[1]
        fields = line.split("\t")
        if len(fields) == 3 and re.match(r"(?:v?div(?:ss|sd|ps|pd|sh|ph)|f(?:i)?div\w*)\b", fields[2]):
            divides.append((owner, fields[2].split()[0]))
    if len(divides) != 2 or any("serde_json" not in owner or op != "divsd" for owner, op in divides):
        raise ValueError("different hardware division inventory")
    print("five inference calls resolve to the checked integer divider")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("service", type=Path)
    cli.add_argument("z3", type=Path)
    args = cli.parse_args()
    check(args.service, args.z3)
