"""Replay native syscall 298 dispatch and the compiled Intel PMU path in enrolled x86 EIFs."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import struct
import subprocess
import tempfile

from build_recipient_origin_eif import bootstrap
from canonical_candidate_profile import FIXED_READER_RECIPIENT, candidate
from check_guest_sleep_remainder import enrolled_elf, text_symbol
from check_packet_clock_kernel import instructions

HERE = Path(__file__).resolve().parent
NUMBER = 298


def require(condition, message):
    if not condition:
        raise ValueError(message)


def dispatch(image, start, number):
    text = subprocess.check_output(["objdump", "-dw", "--no-show-raw-insn", f"--start-address={start}",
                                    f"--stop-address={0xffffffff81003a80}", image], text=True)
    rows = {int(pc,16): (op,args.strip()) for pc,op,args in re.findall(
        r"^([0-9a-f]+):[ \t]+(\S+)[ \t]*(.*)$",text,re.M)}
    after = dict(zip(rows,list(rows)[1:]))
    pc = start
    seen = set()
    compare = None
    while pc not in seen:
        seen.add(pc)
        op,args = rows[pc]
        if op == "call":
            return int(args,16)
        if op == "cmp":
            val = re.fullmatch(r"\$(0x[0-9a-f]+),%esi",args)
            require(val,"unexpected dispatch operands")
            compare = int(val[1],16)
        elif op in ("je","ja","jbe"):
            require(compare is not None, "branch before comparison")
            if {"je":number==compare,"ja":number>compare,"jbe":number<=compare}[op]:
                pc = int(args,16)
                continue
        else:
            require((op,args) in (("endbr64",""),("push","%rbp"),("mov","%rsp,%rbp")),"unexpected dispatcher operation")
        pc = after[pc]
    raise ValueError("dispatch loop")


def audit(image, elf):
    def symbol(index,name):
        return text_symbol(elf,index,name)
    entry = symbol(77845,"do_syscall_64")
    switch = symbol(34,"x64_sys_call")
    handler = symbol(17917,"__x64_sys_perf_event_open")
    implementation = symbol(17849,"__do_sys_perf_event_open")
    unused = symbol(40,"__x64_sys_ni_syscall")
    path = instructions(image,entry+14,entry+69)
    require(path[3:13] == ["cmp $0x1c5,%eax",f"ja {entry+0x72:#x}","movslq %eax,%rdx",
                           "cmp $0x1c6,%rdx","sbb %rdx,%rdx","mov %eax,%esi","mov %rbx,%rdi",
                           "and %edx,%esi",f"call {switch:#x}","mov %rax,0x50(%rbx)"],
            "different ordinary native syscall entry")
    require(dispatch(image,switch,NUMBER)==handler,"syscall 298 target changed")
    require(instructions(image,handler,handler+39)==[
        "endbr64","push %rbp","mov 0x70(%rdi),%rax","mov 0x48(%rdi),%r8","mov 0x38(%rdi),%ecx",
        "mov 0x60(%rdi),%edx","mov 0x68(%rdi),%esi","mov %rax,%rdi","mov %rsp,%rbp",
        f"call {implementation:#x}","pop %rbp","jmp 0xffffffff81a39de0"],"different perf handler")
    require(handler!=unused and instructions(image,unused,unused+16)[1]=="mov $0xffffffffffffffda,%rax",
            "different ENOSYS stub")

    allocation=symbol(17727,"perf_event_alloc")
    initialize=symbol(17639,"perf_init_event")
    require(instructions(image,implementation+0x1dd,implementation+0x1e2)==[f"call {allocation:#x}"]
            and instructions(image,allocation+0x365,allocation+0x36a)==[f"call {initialize:#x}"],
            "missing concrete perf event allocation or initialization")
    intel=symbol(78865,"intel_pmu_init")
    mapping=symbol(516,"intel_pmu_event_map")
    require(instructions(image,intel+0x5a,intel+0x69)==[
        "mov $0xa,%esi","xor %r8d,%r8d","mov %esi,%eax","mov %r8d,%ecx","cpuid"],
        "different architectural PMU probe")
    require(instructions(image,intel+0x69,intel+0x85)==[
        "mov %eax,%r9d","mov %edx,%r13d","mov %ecx,%r8d","mov %eax,%esi","shr $0x18,%r9d",
        "mov %ecx,%r12d","cmp $0x6,%r9b",f"jbe {intel+0xcbe:#x}"]
            and instructions(image,intel+0xcbe,intel+0xcc8)[0]=="mov $0xffffffed,%eax",
            "different insufficient-event ENODEV path")
    require(instructions(image,mapping,mapping+20)==[
        "endbr64","movslq %edi,%rdi","mov -0x7d64d100(,%rdi,8),%rax","jmp 0xffffffff81a39de0"],
        "different Intel hardware event map")
    address = (1<<64)-0x7d64d100+8 # PERF_COUNT_HW_INSTRUCTIONS == 1
    phoff, = struct.unpack_from("<Q",elf,32)
    size,count=struct.unpack_from("<HH",elf,54)
    for i in range(count):
        kind,_,off,base,_,filesz,_,_=struct.unpack_from("<IIQQQQQQ",elf,phoff+i*size)
        if kind==1 and base<=address and address+8<=base+filesz:
            event,=struct.unpack_from("<Q",elf,off+address-base)
            break
    else:
        raise ValueError("event-map address outside file-backed segments")
    require(event==0xc0,"different compiled Intel instructions event")
    return dict(syscall=NUMBER,handler=hex(handler),implementation=hex(implementation),
                enosys_stub=hex(unused),intel_instructions_event=hex(event))


def check(service, origin, diagnostic=None):
    def pin(fixture):
        return json.loads((HERE/fixture/"guest-image.json").read_bytes())["image_sha256"]
    selections=[(service,candidate(FIXED_READER_RECIPIENT).image),
                (origin,pin("recipient-pair-v2-fixture"))]
    if diagnostic:
        selections.append((diagnostic,pin("guest-counter-fixture")))
    kernels=[bootstrap(image,digest)[1][0][1] for image,digest in selections]
    require(all(k==kernels[0] for k in kernels),"different kernel sections")
    with tempfile.TemporaryDirectory() as tmp:
        packed=Path(tmp)/"bzImage"
        packed.write_bytes(kernels[0])
        elf=enrolled_elf(packed)
        image=Path(tmp)/"vmlinux"
        image.write_bytes(elf)
        result=audit(image,elf)
        offset=0x200000+0x36ed
        require(elf[offset]==0xe8,"stale dispatch mutation")
        # Redirect just the selected dispatch leaf to the real ENOSYS handler.
        changed=bytearray(elf)
        struct.pack_into("<i",changed,offset+1,0x3a80-(0x36ed+5))
        image.write_bytes(changed)
        try:
            audit(image,changed)
        except ValueError as e:
            require(str(e)=="syscall 298 target changed","control failed for another reason")
        else:
            raise ValueError("undetected ENOSYS substitution")
    return dict(eif_sha256=[digest for _,digest in selections],kernel_sha256=hashlib.sha256(kernels[0]).hexdigest(),**result)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("service",type=Path)
    cli.add_argument("origin",type=Path)
    cli.add_argument("--diagnostic",type=Path)
    args=cli.parse_args()
    print(json.dumps(check(args.service,args.origin,args.diagnostic),indent=2))
