"""Check the enrolled private action's successful credential, child exit and quote gates."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

from check_recipient_completion_order import Routine, output, require

HERE=Path(__file__).resolve().parent


def check(path):
    pin=json.loads((HERE/"private-completion-fixture/release.json").read_bytes())["origin"]
    require(sha256(path.read_bytes()).hexdigest()==pin,"different completion origin")
    check_body(path)


def check_body(path):
    syms=output("nm","-nSC",path)
    sizes={int(a,16):int(n,16) for a,n in re.findall(r"^(\w+) (\w+) [tT] ",syms,re.M)}
    rel=output("readelf","-Wr",path)
    require(re.search(r"^0*53d498\s+\w+ R_X86_64_RELATIVE\s+1b4980$",rel,re.M),"different completion function")
    def gates(start, stop, instructions, forbidden):
        r=Routine(path,start,sizes[start])
        if start==0x1a0480:
            # Rust's diverging Option::expect_failed has no normal fallthrough.
            # The cold call ends immediately before the ordinary second wait.
            require(re.search(r"^0*53cfa8\s+\w+ R_X86_64_RELATIVE\s+4c4ee0$",rel,re.M)
                    and "T core::option::expect_failed" in next(row for row in syms.splitlines()
                    if row.startswith("00000000004c4ee0 ")), "different cold panic edge")
            require("53cfa8" in r.code[0x1a1534][1],"different panic slot")
            r.edges[0x1a1534]=set()
        require(r.reaches(start,stop),"unreachable success")
        for pc,op,operand in instructions:
            r.instruction(pc-start,op,operand)
            require(not r.reaches(start,stop,pc),f"success bypasses {pc:x}")
        for pc in forbidden:
            require(not r.reaches(pc,stop),f"rejection at {pc:x} reaches success")

    gates(0x19ffe0,0x1a023f,[
        (0x1a014b,"call","*"),(0x1a01c2,"cmp","$0x1,%rax"),(0x1a01c8,"testb","$0x28,0x50(%rsp)"),
        (0x1a01cf,"cmpb","$0x2,0xf(%rsp)"),(0x1a01f3,"cmpl","$0x1,0x8(%rax)"),
        (0x1a01f9,"cmpl","$0x2,0xc(%rax)"),(0x1a01ff,"cmpq","$0x1c,(%rax)"),
        (0x1a021e,"cmp","%ecx,0x10(%rax)"),(0x1a0226,"call","*"),(0x1a022c,"cmp","%eax,%ebx"),
        (0x1a0230,"movzbl","0xf(%rsp),%eax"),(0x1a023a,"mov","%al,0x1(%rcx)")],[0x1a0246])
    for slot,sym in ((0x53d050,"recvmsg"),(0x53d058,"geteuid")):
        require(re.search(rf"^0*{slot:x}\s+\w+ R_X86_64_GLOB_DAT\s+\w+ {sym}@GLIBC_",rel,re.M),
                "wrong receiver import")
    # The same fd returned by bind enables SO_PASSCRED and is passed by
    # reference. The expected PID comes from Child+8 returned by Process::new.
    gates(0x1a0480,0x1a144f,[(0x1a061f,"call","1acb60"),(0x1a063b,"mov","0x1cc(%rsp),%r12d"),
          (0x1a0643,"movl","$0x1,0x290(%rsp)"),(0x1a0656,"mov","%r12d,%edi"),
          (0x1a0659,"mov","$0x1,%esi"),(0x1a065e,"mov","$0x10,%edx"),(0x1a0669,"call","*"),
          (0x1a069e,"mov","%r12d,0x3c(%rsp)"),(0x1a1384,"lea","0x1420(%rsp),%rdi"),
          (0x1a1394,"call","19f3c0"),(0x1a13dc,"mov","0x1428(%rsp),%r13"),
          (0x1a1444,"lea","0x3c(%rsp),%rsi"),(0x1a1449,"mov","%r13d,%edx")],[0x1a073c,0x1a13a5])
    require(re.search(r"^0*53d078\s+\w+ R_X86_64_GLOB_DAT\s+\w+ setsockopt@GLIBC_",rel,re.M),
            "wrong socket option import")
    # Process::new has an indirect tail jump in an unrelated error route.
    # Its ordinary pidfd_open and Child result copy are one linear block.
    new=output("objdump","-dw","--no-show-raw-insn","--start-address=0x19f3c0","--stop-address=0x19f405",path)
    for instruction in ("mov    0x8(%rsi),%esi","mov    $0x1b2,%edi","53cf88 <syscall@GLIBC_",
                        "movups (%rbx),%xmm0","movups %xmm0,(%r14)"):
        require(instruction in new,"different pidfd_open result layout")
    gates(0x1ad590,0x1ad64a,[(0x1ad5aa,"call","*"),(0x1ad5b0,"cmpb","$0x0,(%rsp)"),
          (0x1ad5bd,"mov","0x4(%rsp),%r12d"),(0x1ad613,"test","%r12d,%r12d")],[0x1ad618])
    wait=re.search(r"^0*53cfb8\s+\w+ R_X86_64_RELATIVE\s+(\w+)$",rel,re.M)
    require(wait and any(row.startswith(f"{int(wait[1],16):016x} ") and "Child>::wait" in row
                         for row in syms.splitlines()),"different child wait target")
    gates(0x1a0480,0x1a1724,[(0x1a144f,"call","19ffe0"),(0x1a1454,"cmpb","$0x1,0x290(%rsp)"),
          (0x1a147d,"movzbl","0x291(%rsp),%ebp"),(0x1a14c1,"call","19f540"),(0x1a154a,"call","19f540"),
          (0x1a164c,"call","1afad0"),(0x1a1651,"cmpb","$0x1,0x40(%rsp)")],[0x1a145e,0x1a1658])
    require(re.search(r"^0*53d1d8\s+\w+ R_X86_64_RELATIVE\s+460f30$",rel,re.M)
            and "0000000000460f30 00000000000000ce T <confined_tee::noise::Primitives as confined_boundary::noise_nk::Primitives>::open" in syms,
            "different authenticated request opener")
    gates(0x1a49a0,0x1a4b32,[(0x1a4aa6,"push","%rbp"),(0x1a4aa9,"call","*"),(0x1a4ab3,"test","$0x1,%al"),
          (0x1a4ac2,"cmp","%r14,%rdx"),(0x1a4add,"cmpb","$0x1,0x0(%rbp)"),(0x1a4b1d,"lea","0x9(%rbp),%rsi"),
          (0x1a4b2e,"lea","-0x9(%r14),%rdx"),(0x1a4b32,"call","1afd80")],[0x1a4c0c,0x1a4c47])
    gates(0x1a0480,0x1a0f22,[(0x1a04be,"mov","%rsi,%rbp"),(0x1a0f1a,"mov","$0x41,%edx"),
          (0x1a0f1f,"mov","%rbp,%rsi"),(0x1a0f22,"call","1aeca0")],[])
    gates(0x1adb30,0x1ae0db,[(0x1adb6e,"mov","%rsi,%r15"),(0x1adb94,"mov","%r15,0x30(%rsp)"),
          (0x1adf56,"mov","0x30(%rsp),%rsi"),(0x1adf5b,"call","1a0480"),(0x1adf60,"cmpb","$0x1,0x340(%rsp)"),
          (0x1ae004,"call","1a22f0"),(0x1ae009,"test","%rax,%rax"),
          (0x1ae0ba,"call","1ad590"),(0x1ae0bf,"test","%rax,%rax")],[0x1add37])
    gates(0x1afd80,0x1afe72,[(0x1afdc6,"cmp","$0x81,%r14"),(0x1afdd3,"lea","0x40(%rbx),%rsi"),
          (0x1afddc,"call","1adb30"),(0x1afde1,"cmpb","$0x1,0x58(%rsp)"),
          (0x1afe1e,"lea","0x20(%rbx),%rdx"),(0x1afe22,"movups","0x59(%rsp),%xmm0"),
          (0x1afe27,"movups","0x69(%rsp),%xmm1"),(0x1afe3b,"lea","0x20(%rsp),%rcx"),
          (0x1afe40,"mov","%rbx,%rsi"),(0x1afe43,"call","*"),
          (0x1afe62,"cmp","$0x3fff,%rax")],[0x1afde8,0x1afeb7,0x1afe9f])


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("origin",type=Path)
    cli.add_argument("--release-build",type=Path)
    args=cli.parse_args()
    check(args.origin)
    if args.release_build:
        pins=json.loads((HERE/"private-completion-fixture/release.json").read_bytes())
        for name,file in (("origin","private-ingress-origin"),("caller","private-ingress-client"),
                          ("offer_verifier","verify-private-ingress"),("completion_verifier","verify-private-completion")):
            require(sha256((args.release_build/file).read_bytes()).hexdigest()==pins[name],
                    f"rebuild differs from pinned {name}")
    print("credentialed dequeue, upstream relay finish, addressed child completion and caller fields dominate success")
