"""Bind the four public allocations to the readiness predecessor in the reserved release."""
import argparse
import json
from pathlib import Path
import subprocess

from check_bpe_tables_native import indirect_target
from check_cache import instructions
from check_late_caller_order import require
from check_timed_poll import dominates
from check_ready_caller_order import approve_before_flights, readiness_exchange
from check_wipe import block
from compare_response_decoder import Image

CALLER = "9df25bb34d78ce4ce85ad4799a8b19dbe626c2b46f787191c32bf736ff9e4af9"


def check(path):
    image = Image(path, CALLER)
    def body(pc, suffix, kind):
        require(suffix in image.names[pc], "wrong caller symbol")
        return instructions(path, image.names[pc], kind)
    main = body(0x18f3f0, "22private_ingress_client4main", "t")
    reserve = body(0x191e80, "15reserve_request", "T")
    submit = body(0x18e550, "15ReservedRequest6submit", "t")
    secret = body(0x413160, "12SecretBuffer3new", "T")
    wrapper = body(0x1903d0, "rust_alloc_zeroed", "T")
    system = body(0x441a40, "rdl_alloc_zeroed", "t")
    connect=body(0x18ebe0,"13connect_nitro","t")
    effects=body(0x1872c0,"7effects7connect","t")
    block(main,0x18f9bd,"call 18ebe0")
    block(main,0x18f9d3,"cmp $0x2,%r15b\nje 18f98c")
    require(connect[0x18ed29][1]=="call 1872c0" and effects[0x1874d9][1]=="call 189c30"
            and "6client7approve" in image.names[0x189c30],"different connected approval path")
    approve_before_flights(effects,image)
    readiness_exchange(body(0x18e4b0,"18caller_input_ready7confirm","t"),path,0x4dc098,0x4dc0a0)
    block(main,0x18fbb7,"mov $0x81,%edx\ncall *0x34c55e(%rip)")
    require(indirect_target(image,main[0x18fbbc])==min(reserve),"wrong reserve target")
    block(main,0x18fbd2,"cmp $0xffffffffffffffff,%r15\nje 18fc3a")
    block(main,0x18fc03,"call 18e4b0\ntest %rax,%rax\njne 18fc2a")
    require("caller_input_ready7confirm" in image.names[0x18e4b0],"wrong readiness target")
    block(main,0x18fc1a,"mov $0x41,%edx\ncall *0x34c503(%rip)")
    require("10read_exact" in image.names[indirect_target(image,main[0x18fc1f])],"other private read")
    require(main[0x18fcda][1]=="call 18e550","other submission")
    for pc, target in ((0x18f9bd,0x18fbbc),(0x18f9d7,0x18fbbc),(0x18fbbc,0x18fc03),
                       (0x18fbd6,0x18fc03),(0x18fc03,0x18fc1f),(0x18fc0b,0x18fc1f),
                       (0x18fc1f,0x18fcda)):
        dominates(main,target,(pc,main[pc][0]))
    dominates(main,0x18fcda,(0x18fc9f,0x18fcbd))  # stdin EOF
    # A ready edge that skips the result test must be rejected.
    bypass = dict(main)
    bypass[0x18fbbc]=(main[0x18fbbc][0],"jmp 18fc03")
    try:
        dominates(bypass,0x18fc03,(0x18fbd6,0x18fbd8))
    except ValueError as exc:
        require("unguarded call" in str(exc),"different mutation failure")
    else:
        raise ValueError("accepted premature confirmation")

    sites=(0x1923f1,0x192409,0x19242b,0x192448)
    require([indirect_target(image,reserve[pc]) for pc in sites]==
            [min(secret),min(wrapper),min(wrapper),min(secret)],"changed reservation constructors")
    for pc in sites:
        dominates(reserve,0x192460,(pc,reserve[pc][0]))
    block(reserve,0x1923de,"mov 0x12c(%rsi),%r12d\nlea 0x9(%rdx),%rsi")
    block(reserve,0x1923f7,"add $0x19,%r14")
    block(reserve,0x192401,"mov $0x1,%esi\nmov %r14,%rdi")
    block(reserve,0x192421,"mov $0xf01a,%edi\nmov $0x1,%esi")
    block(reserve,0x19243d,"add $0xa,%r12\nlea 0x48(%rbx),%rdi\nmov %r12,%rsi")
    require(indirect_target(image,secret[0x413195])==min(wrapper),"wrong secret allocator")
    block(secret,0x41318d,"mov $0x1,%esi\nmov %rbx,%rdi")
    block(wrapper,0x1903d0,"jmp 441a40")
    block(system,0x441a4e,"cmp $0x11,%rsi\nsetb %al\ncmp %rdi,%rsi\nsetbe %cl\ntest %cl,%al\nje 441a75")
    block(system,0x441a5f,"mov $0x1,%esi\nmov %rbx,%rdi\nadd $0x10,%rsp\npop %rbx\npop %r14\npop %rbp\njmp *0x9aac3(%rip)")
    reloc=subprocess.check_output(["readelf","-rW",path],text=True).splitlines()
    def got(slot,name):
        return any(line.startswith(f"{slot:016x} ") and name+"@GLIBC" in line and
                   "R_X86_64_GLOB_DAT" in line for line in reloc)
    require(got(0x4dc538,"calloc") and got(0x4dbf38,"memcpy"),"different libc relocation")
    for pc in (0x18e585,0x18e60d):
        end,asm=submit[pc]
        require(asm==f"call *{0x4dbf38-end:#x}(%rip)","different pre-effect copy")
    require([pc for pc,(_,asm) in submit.items() if pc<0x18e64c and asm.startswith("call ")]==
            [0x18e585,0x18e60d] and submit[0x18e64c][1]=="call 1878e0"
            and "7effects7request" in image.names[0x1878e0],"different submission effect boundary")
    return dict(caller_sha256=CALLER,reserve_call_pc=0x18fbbc,allocation_call_sites=list(sites),
                allocation_bytes_for_0xf000_limit=[138,154,61466,61450],ready_call_pc=0x18fc03,
                stdin_read_pc=0x18fc1f,submit_call_pc=0x18fcda,request_effect_call_pc=0x18e64c)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("caller",type=Path)
    print(json.dumps(check(cli.parse_args().caller),indent=2))
