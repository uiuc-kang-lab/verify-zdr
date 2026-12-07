"""Bind the bounded composition proof to the two enrolled native images."""
import argparse
from pathlib import Path
import re
import subprocess

from check_cache import instructions
from check_combining_native import check as check_combining, check_decomposition_capacity
from check_decomposition_native import compare_encoder
from check_fixed_order_native import check_insert
from check_wipe import block
from compare_response_decoder import Image, digest

CLIENT = "6b45d42203d106c1811ff45b6b2b37f22d4345348de4cfd030dcb91e18790e73"
HELPER = "09710a87f65123b27b79c9f8eb60f15eaf0d06925fc9900f1667513d48b9e89b"
TABLE = "0366c65468904421ab7a6a76cfede59b28c60e77d0e907bbed24d4b644b8765f"


def transfers(code, begin, end):
    return [asm for pc, (_, asm) in code.items() if begin <= pc < end
            and asm.startswith(("j", "call", "ret"))]


def addresses(code, begin, end):
    return [addr for pc, (_, asm) in code.items()
            if begin <= pc < end and not asm.startswith("lea ") and "nop" not in asm
            for addr in re.findall(r"\(([^)]+)\)", asm)]


def check_rounds(path, image, classes, *, fixed_record=False, rounds=None):
    lookup = instructions(path, "16composition_scan6lookup", "t")
    tree = min(lookup)
    block(lookup, tree+0xe, f"mov %rcx,%r14\nsub %rdx,%r14\njne {tree+0x25:x}")
    block(lookup, tree+0x27, """shr $1,%r14
add %rdx,%r14
lea 0x0(,%r14,4),%rdi
lea (%rdi,%rdi,2),%rdi""")
    end, load = lookup[tree+0x65]
    displacement = re.fullmatch(r"lea (-?0x[0-9a-f]+)\(%rip\),%rcx", load)
    if not displacement or digest(image.data(".rodata", end+int(displacement[1],16), 11280)) != TABLE:
        raise ValueError("different Unicode composition table")
    block(lookup, end, """mov (%rdi,%rcx,1),%r13d
mov 0x4(%rdi,%rcx,1),%r15d
mov 0x8(%rdi,%rcx,1),%ecx""")
    # Three range checks use 12*mid. All three succeed for mid below 940.
    if transfers(lookup, tree+0x25, tree+0xfd) != [
        f"{'ja' if fixed_record else 'jae'} {tree+0x117:x}", f"jae {tree+0xfd:x}", f"jae {tree+0x113:x}",
        f"call {tree:x}", f"call {tree:x}", "ret",
    ]:
        raise ValueError("unexpected composition tree edge")
    if set(addresses(lookup,tree+0x25,tree+0xfd)) != {"%rsp", "%rdi,%rcx,1"}:
        raise ValueError("unexpected composition tree data address")
    pair = instructions(path, "16composition_scan4pair", "t")
    p = min(pair)
    block(pair,p+9,f"mov $0x3ac,%ecx\nxor %edx,%edx\ncall {tree:x}")
    if transfers(pair, p, max(pair)+1) != [f"call {tree:x}", "ret"] or set(addresses(pair,p,max(pair)+1)) != {"%rsp"}:
        raise ValueError("different Hangul selection schedule")

    store = instructions(path, "17fixed_composition5store", "t")
    s = min(store)
    block(store,s+0x10,"xor %r11d,%r11d")
    block(store,s+0x20,f"cmp %r11,%rsi\nje {s+0x87:x}")
    block(store,s+0x6c,f"mov %r14d,(%rdi,%r11,4)\ninc %r11\ncmp $0xa5,%r11\njne {s+0x20:x}")
    if transfers(store,s,s+0x87) != [f"je {s+0x87:x}", f"jne {s+0x20:x}", "ret"]:
        raise ValueError("different store sweep")
    if set(addresses(store,s,s+0x87)) != {"%rsp", "%rdi,%r11,4"}:
        raise ValueError("private destination address in store sweep")
    if rounds is None:
        rounds = instructions(path, "17fixed_composition7bounded", "t")
    r = min(rounds)
    guard = r + (0x192 if fixed_record else 0x199)
    block(rounds,r+(0x31 if fixed_record else 0x32),"xor %eax,%eax")
    block(rounds,r+0x40,f"cmp %rax,0x8(%rsp)\nje {guard:x}\nmov 0x30(%rsp),%r13\nmov 0x0(%r13,%rax,4),%ebp")
    block(rounds,r+(0x16c if fixed_record else 0x173),f"inc %rax\nmov %ebp,%r12d\ncmp $0xa5,%rax\njne {r+0x40:x}")
    if transfers(rounds,r,guard) != [f"je {guard:x}", f"call {classes:x}", f"call {p:x}",
                                       f"call {s:x}", f"jne {r+0x40:x}", "ret"]:
        raise ValueError("different composition round")
    if set(addresses(rounds,r,guard)) != {"%rsp", "%r13,%rax,4"}:
        raise ValueError("private index in composition round")
    return r


def check(path, checksum):
    image = Image(path, checksum)
    check_combining(path, checksum)
    insertion = check_insert(path)
    classes = min(instructions(path, "14combining_scan6lookup", "t"))
    order = instructions(path, "13ordered_batch9formatted", "t")
    o = min(order)
    block(order, o+0x79, "mov $0x14,%eax")
    block(order, o+0x90, "mov %rax,0x10(%rsp)")
    block(order, o+0x24a, f"add $0x18,%rax\ncmp $0xc8c,%rax\njne {o+0x90:x}")
    if transfers(order, o+0x90, o+0x254) != [f"call {classes:x}", f"call {insertion:x}"]*4:
        raise ValueError("different canonical-ordering schedule")
    if set(addresses(order, o+0x90, o+0x254)) != {"%rsp", "%rsp,%rax,1"}:
        raise ValueError("different ordering data operands")
    block(order, o+0x2b2, f"inc %rdx\ncmp %rdx,%rax\njne {o+0x290:x}")

    r = check_rounds(path, image, classes)
    caller = instructions(path,"15encode_selected","t")
    c = min(caller)
    block(caller,c+0x84,f"cmp $0xa4,%rbp\njbe {c+0x4ab:x}\nmov 0x18(%rsp),%rdi\nmov %rbp,%rsi\ncall {r:x}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("client", "helper", "previous_helper"):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    check_decomposition_capacity()
    check(args.client, CLIENT)
    check(args.helper, HELPER)
    compare_encoder(args.helper, args.previous_helper, padded=True, formatted=True)
    for prompt in ("A\u0305\u0301", "A\u0327\u0301", "\u0301e\u0301", "\u1100\u1161\u11a8",
                   "\uac00\u11a8", "가\0각", "a" + "\u0315\u0300"*15):
        old, new = (subprocess.check_output([exe], input=prompt.encode())
                    for exe in (args.previous_helper, args.helper))
        if not any(old) or new != old:
            raise ValueError("changed encoded request")
    print("both composition schedules and bounded request controls matched")


def check_composition_flow(image, code, classes):
    """Propagate public address arguments through the canonical composition calls."""
    from check_record_address_flow import audit
    tree = code("16composition_scan6lookup")
    pair = code("16composition_scan4pair")
    store = code("17fixed_composition5store")
    rounds = code("17fixed_composition7bounded")
    signatures = {min(classes):{"rsi","rdx"}, min(tree):{"rdx","rcx"},
                  min(pair):set(), min(store):{"rdi","rsi"}}

    # The three panic stubs have a common frontier. The preceding bounds
    # predicates are still checked for equality. All table midpoints are
    # in 0..939, so 12*mid <= 11268, below all three checked limits.
    t = min(tree)
    block(tree,t+0x39,f"""cmp $0x2c0f,%rdi
ja {t+0x117:x}
cmp $0x2c0c,%rdi
jae {t+0xfd:x}
mov %rcx,0x10(%rsp)
cmp $0x2c08,%rdi
jae {t+0x113:x}""")
    block(tree,t+0x7e,f"""mov %ebp,%edi
mov %esi,%r12d
mov %r14,%rcx
call {t:x}
mov %rax,%rbx
inc %r14
mov %ebp,%edi
mov %r12d,%esi
mov %r14,%rdx
mov 0x10(%rsp),%rcx
call {t:x}""")
    audit(image,tree,signatures[t],signatures,stop=0xfd,failure_exits=(0x113,0x117))
    audit(image,classes,signatures[min(classes)],signatures,stop=0x93)
    audit(image,pair,set(),signatures)
    audit(image,store,signatures[min(store)],signatures,stop=0x87)
    audit(image,rounds,{"rdi","rsi"},signatures,stop=0x192)
