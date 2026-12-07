"""Check the compiled caller's approval, session/nonce preparation, acknowledgement and private read."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import struct
import subprocess

from caller_ready_control import PROFILE, enrollment
from check_bpe_tables_native import indirect_target
from check_cache import instructions
from check_late_caller_order import SOURCES, require
from check_receipt_byte_order import ordered
from check_timed_poll import dominates
from check_wipe import block
from compare_response_decoder import Image


def approve_before_flights(effects,image):
    block(effects,0x1874de,"cmpq $0xffffffffffffffff,0x358(%rsp)\nje 18766d")
    block(effects,0x187741,"""cmp $0x4,%al
ja 18788c
lea 0x88(%rsp),%rdi
movzbl %al,%eax
lea -0xfd75b(%rip),%rcx
movslq (%rcx,%rax,4),%rax
add %rcx,%rax
jmp *%rax""")
    offsets = struct.unpack("<5i",image.data(".rodata",0x8a000,20))
    table = {0x187762:[0x8a000+d for d in offsets]}
    dominates(effects,0x187762,(0x187743,0x187749),jump_tables=table)
    for io in (0x187566,0x1875b3,0x18762a):
        dominates(effects,io,(0x1874e7,0x1874ed),jump_tables=table)


def readiness_exchange(ready,caller,recv,send):
    rel = subprocess.check_output(["readelf","-rW",caller],text=True)
    for slot,name in ((recv,"recv"),(send,"send")):
        require(any(row.startswith(f"{slot:016x} ") and f" {name}@GLIBC_2.2.5 " in row
                    and "R_X86_64_GLOB_DAT" in row for row in rel.splitlines()),"different readiness operation")
    block(ready,0x18e4c5,f"""mov %rsp,%rsi
mov $0x21,%edx
xor %edi,%edi
mov $0x20,%ecx
call *{recv-0x18e4da:#x}(%rip)
cmp $0x21,%rax
jne 18e50c
cmpb $0x51,(%rsp)
jne 18e50c
movb $0x59,(%rsp)
mov %rsp,%rsi
mov $0x21,%edx
xor %edi,%edi
mov $0x4000,%ecx
call *{send-0x18e4ff:#x}(%rip)
cmp $0x21,%rax
jne 18e528
xor %eax,%eax
add $0x28,%rsp
ret""")
    for edge in ((0x18e4d4,0x18e4da),(0x18e4de,0x18e4e0),(0x18e4e4,0x18e4e6)):
        dominates(ready,0x18e4f9,edge)
    dominates(ready,0x18e50b,(0x18e503,0x18e505))


def check(stage, caller):
    release = enrollment()
    image = Image(caller,release["caller_sha256"])
    for path,pin in release["sources"].items():
        require(sha256((stage/path).read_bytes()).hexdigest() == pin,"changed staged readiness source")
    main_source = (stage/"tee/nitro/examples/private-ingress-client/main.rs").read_text()
    ordered(main_source,"protocol::connect_nitro(","read_exact(&mut input[..64])?",
            "let mut stdin=io::stdin().lock();","caller_input_ready::confirm()?;",
            "stdin.read_exact(&mut input[64..])?","protocol::request(")
    for path in list(SOURCES)[1:]:
        require(release["sources"][path] == SOURCES[path],"different enrolled protocol/approval source")
    def body(pc,name):
        require(name in image.names[pc],"different compiled caller symbol")
        return instructions(caller,image.names[pc],"t")
    main = body(0x18f1d0,"22private_ingress_client4main")
    ready = body(0x18e4b0,"18caller_input_ready7confirm")
    connect = body(0x18e550,"13connect_nitro")
    effects = body(0x1872c0,"7effects7connect")
    require(connect[0x18e699][1] == "call 1872c0" and effects[0x1874d9][1] == "call 189c30"
            and "6client7approve" in image.names[0x189c30],"different connected approval path")
    approve_before_flights(effects,image)
    require(main[0x18f75e][1]=="call 18e550" and main[0x18f90b][1]=="call 18e4b0"
            and main[0x18f9d9][1]=="call 18e790" and "8protocol7request" in image.names[0x18e790],
            "different connect/ready/request target")
    block(main,0x18f774,"cmp $0x2,%r15b\nje 18f72d")
    block(main,0x18f87d,"mov $0x40,%edx\ncall 187f90")
    require("18default_read_exact" in image.names[0x187f90],"different nonce read")
    for pc,part in ((0x18f8e9,"5stdin"),(0x18f8f9,"4lock"),(0x18f927,"10read_exact"),(0x18f98f,"4read")):
        require(part in image.names[indirect_target(image,main[pc])],"different stdin ABI")
    for edge in ((0x18f75e,0x18f763),(0x18f778,0x18f77a),(0x18f882,0x18f887),
                 (0x18f897,0x18f89d),(0x18f8f9,0x18f8ff)):
        dominates(main,0x18f90b,edge)
    block(main,0x18f910,"test %rax,%rax\njne 18f932\nlea 0x140(%rsp),%rsi\nlea 0x60(%rsp),%rdi\nmov $0x41,%edx")
    dominates(main,0x18f927,(0x18f90b,0x18f910))
    dominates(main,0x18f927,(0x18f913,0x18f915))
    dominates(main,0x18f9d9,(0x18f930,0x18f97b))
    dominates(main,0x18f9d9,(0x18f9a1,0x18f9bf))
    readiness_exchange(ready,caller,0x4db9d8,0x4db9e0)
    return dict(profile=PROFILE,caller_sha256=release["caller_sha256"],sources=release["sources"],
                successful_connect=0x18f75e,nonce_read=0x18f882,stdin_lock=0x18f8f9,ready_call=0x18f90b,
                receive_challenge=0x18e4d4,send_confirmation=0x18e4f9,read_exact=0x18f927,
                read_eof=0x18f98f,request_call=0x18f9d9,private_width=65)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stage",type=Path)
    cli.add_argument("caller",type=Path)
    args = cli.parse_args()
    print(json.dumps(check(args.stage,args.caller),indent=2))
