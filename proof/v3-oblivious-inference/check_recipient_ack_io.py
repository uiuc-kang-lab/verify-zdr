"""Check the successful encrypted ACK transfer inside the enrolled origin socketpair."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

from check_recipient_completion_order import output, require
from check_recipient_process_wait import BLOCKING
from check_recipient_wait_runtime import Code, LIBC, runtime


def loop_cost(image, base, slot, slot_displacement):
    code = Code(image, [(base, base + 0x10b)])
    code.operands([
        (base + 14, "test", "%rdx,%rdx"), (base + 17, "je", f"{base + 247:x}"),
        (base + 23, "mov", "%rdx,%rbx"), (base + 26, "mov", "%rsi,%r14"),
        (base + 29, "mov", "%rdi,%r15"),
        (base + 32, "mov", f"{slot_displacement:#x}(%rip),%r13"),
        (base + 46, "jmp", f"{base + 105:x}"),
        (base + 96, "test", "%rbx,%rbx"), (base + 99, "je", f"{base + 247:x}"),
        (base + 105, "mov", "%r15,%rdi"), (base + 108, "mov", "%r14,%rsi"),
        (base + 111, "mov", "%rbx,%rdx"), (base + 114, "call", "*%r13"),
        (base + 117, "cmp", "$0x1,%rax"), (base + 121, "jne", f"{base + 160:x}"),
        (base + 160, "test", "%rdx,%rdx"), (base + 163, "je", f"{base + 267:x}"),
        (base + 165, "mov", "%rbx,%rax"), (base + 168, "sub", "%rdx,%rax"),
        (base + 171, "jb", f"{base + 276:x}"), (base + 173, "add", "%rdx,%r14"),
        (base + 176, "mov", "%rax,%rbx"), (base + 179, "jmp", f"{base + 96:x}"),
        (base + 247, "xor", "%edx,%edx"), (base + 249, "mov", "%rdx,%rax"),
    ])
    require(base + 39 + slot_displacement == slot, "different leaf address slot")
    choices = {base + 17: ("je", False), base + 121: ("jne", True),
               base + 163: ("je", False), base + 171: ("jb", False), base + 99: ("je", True)}
    whole = code.path(base, choices, calls=[base + 114])
    # A successful short transfer takes precisely the same instructions as a
    # final transfer up to and including the backedge test. The fallthrough
    # resumes at the first argument load; there is no second copy or padding.
    require(code.next_pc[base + 99] == base + 105, "different short return")
    entry = len([pc for pc in code.rows if base <= pc <= base + 46])
    exit_cost = len([pc for pc in code.rows if base + 247 <= pc <= base + 266])
    return entry + exit_cost, whole - entry - exit_cost


def check(origin, libc):
    require(sha256(origin.read_bytes()).hexdigest() == BLOCKING and
            sha256(libc.read_bytes()).hexdigest() == LIBC, "different enrolled executable or libc")
    site = Code(origin, [(0x1a7b4f, 0x1a7b63), (0x1a8664, 0x1a867f)])
    site.operands([(0x1a7b54,"mov","$0x1b,%edx"), (0x1a7b5e,"call","1a9800"),
                   (0x1a8664,"cmpq","$0x1b,0xc0(%rsp)"), (0x1a866d,"jne","1a86ec"),
                   (0x1a866f,"mov","$0x1b,%edx"), (0x1a867a,"call","1aa190")])
    relocs = output("readelf","-Wr",origin)
    symbols = output("objdump","-T",libc)
    native = Code(origin, [(0x4ad500,0x4ad557), (0x4adb00,0x4adb55)])
    native.operands([(0x4ad507,"mov","(%rdi),%edi"),(0x4ad50c,"xor","%ecx,%ecx"),
                     (0x4ad50e,"call","*0x8ba94(%rip)"),(0x4ad514,"cmp","$0xffffffffffffffff,%rax"),
                     (0x4adb07,"mov","(%rdi),%edi"),(0x4adb09,"mov","$0x4000,%ecx"),
                     (0x4adb0e,"call","*0x8b49c(%rip)"),(0x4adb1a,"cmp","$0xffffffffffffffff,%rax")])
    leaves = [native.path(0x4ad500,{0x4ad518:("je",False)},calls=[0x4ad50e]),
              native.path(0x4adb00,{0x4adb1e:("jne",True)},calls=[0x4adb0e])]
    cancel = runtime(origin,libc)["cancellation"]
    result = {}
    for name, base, leaf, slot, disp, got, adapter, syscall, leaf_cost in [
        ("recv",0x1a9800,0x4ad500,0x538850,0x38f029,0x538fa8,0x112120,45,leaves[0]),
        ("send",0x1aa190,0x4adb00,0x5388c0,0x38e709,0x538fb0,0x1121a0,44,leaves[1]),
    ]:
        require(re.search(rf"^0*{slot:x}\s+\w+ R_X86_64_RELATIVE\s+{leaf:x}$",relocs,re.M)
                and re.search(rf"^0*{got:x}\s+\w+ R_X86_64_GLOB_DAT\s+\w+ {name}@GLIBC_2.2.5 ",relocs,re.M)
                and re.search(rf"^0*{adapter:x}\s+.* GLIBC_2.2.5 {name}$",symbols,re.M),
                "different linked socket methods")
        socket = Code(libc,[(adapter,adapter+28)])
        socket.operands([(adapter+13,"push",f"${syscall:#x}"),(adapter+18,"call","8f3c0")])
        adapter_cost = socket.path(adapter,{},calls=[adapter+18])
        fixed, loop_iteration = loop_cost(origin,base,slot,disp)
        result[name] = dict(fixed=fixed, per_positive_return={
            state: loop_iteration + leaf_cost + adapter_cost + cost for state,cost in cancel.items()})
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("origin",type=Path)
    parser.add_argument("libc",type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.origin,args.libc),sort_keys=True,indent=2))
