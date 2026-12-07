"""Check the enrolled client's ordinary exec prefix before CPU feature detection."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
from tempfile import TemporaryDirectory

from check_genuine_frame import DIRECT_CLIENT
from check_recipient_completion_order import output, require
from check_recipient_wait_runtime import Code

ENTRY, CPUID = 0xa70cc0, 0xd6b6bb
EXTENTS = [(ENTRY,0xa70ce2),(0xd6b630,CPUID+2),(0xe1eda0,0xe1ef7c),(0xe1b9c0,0xe1be4f)]
KEYS = ("V3_CHECKPOINT_SOCKET","V3_CHECKPOINT_MONOTONIC_NS","V3_NOTIFICATION_CPU",
        "V3_TRUSTED_CLIENT_ROLE","V3_PRIVATE_FRAME_FD")


def segread(data, address, size):
    ph, = struct.unpack_from("<Q",data,32)
    stride, entries = struct.unpack_from("<HH",data,54)
    for i in range(entries):
        typ,_,off,at,_,length = struct.unpack_from("<IIQQQQ",data,ph+i*stride)
        if typ == 1 and at <= address and address+size <= at+length:
            return data[off+address-at:off+address-at+size]
    raise ValueError("ELF virtual address is outside file-backed load segments")


def audit(image):
    data = image.read_bytes()
    require(struct.unpack_from("<Q",data,24)[0]==ENTRY and
            "INTERP" not in output("readelf","-Wl",image) and "(NEEDED)" not in output("readelf","-Wd",image),
            "different static executable startup")
    code = Code(image,EXTENTS)
    code.operands([
        (0xa70cdb,"addr32","call d6b630"),
        (0xd6b64f,"lea","0x8(%rdx,%rax,8),%rdi"),(0xd6b674,"cmpq","$0x0,-0x8(%rdi)"),
        (0xd6b67b,"call","e1eda0"),(0xd6b687,"call","e1b9c0"),(CPUID,"cpuid",""),
        (0xe1edaa,"xor","%eax,%eax"),(0xe1edbb,"rep","stos %rax,%es:(%rdi)"),
        (0xe1ee00,"cmp","$0x33,%rax"),(0xe1ee06,"mov","0x8(%rdx),%rcx"),
        (0xe1ee0a,"mov","%rcx,(%rsp,%rax,8)"),(0xe1eeec,"mov","0x18(%rsp),%rax"),
        (0xe1ef14,"test","%rax,%rax"),(0xe1ef17,"jne","e1ef46"),
        (0xe1b9d0,"mov","$0x1b,%ecx"),(0xe1b9d5,"xor","%eax,%eax"),
        (0xe1b9e1,"lea","0x8d9f8(%rip),%rbp"),(0xe1b9f0,"lea","0x20(%rsp),%r15"),
        (0xe1b9fb,"rep","stos %rax,%es:(%rdi)"),
        (0xe1ba16,"movzbl","(%r8),%eax"),(0xe1ba40,"movzbl","(%r8,%rax,1),%edx"),
        (0xe1ba50,"cmp","$0x3d,%dl"),(0xe1ba59,"lea","0x1(%r8,%rcx,1),%rsi"),
        (0xe1ba61,"mov","$0x47,%ecx"),(0xe1ba66,"lea","-0xd79145(%rip),%rdi"),
        (0xe1ba88,"movzbl","(%rax),%edx"),(0xe1ba70,"cmp","%dl,%cl"),
        (0xe1ba72,"jne","e1ba8f"),(0xe1ba92,"lea","-0x438819(%rip),%rax"),
        (0xe1ba9c,"mov","(%rax,%r10,4),%eax"),(0xe1baa0,"mov","%rax,%r9"),
        (0xe1baa3,"shl","$0x4,%r9"),(0xe1baa7,"add","%rax,%r9"),
        (0xe1baaa,"shl","$0x3,%r9"),(0xe1baae,"lea","0x69(%rbp,%r9,1),%rdx"),
        (0xe1bab3,"movzbl","(%rdx),%eax"),(0xe1babe,"cmp","$0x9,%r10"),
        (0xe1bad0,"movzbl","(%rcx),%edi"),(0xe1bad8,"cmp","%al,%dil"),
        (0xe1badb,"jne","e1baba"),(0xe1bb3d,"lea","0xf8(%rsp),%r12"),
        (0xe1bb60,"add","$0x18,%r15"),(0xe1bb69,"mov","(%r15),%rbx"),
        (0xe1bb6c,"test","%rbx,%rbx"),(0xe1bb6f,"je","e1bb60"),
    ])
    aliases=[]
    for i in range(9):
        index, = struct.unpack("<I",segread(data,0x9e3280+4*i,4))
        aliases.append(segread(data,0xea93e0+136*index+105,31).split(b"\0",1)[0].decode())
    require(all(key.startswith("V") for key in KEYS) and all(alias.startswith(("M","L")) for alias in aliases)
            and segread(data,0xa2928,15)==b"GLIBC_TUNABLES\0","different startup tunable names")

    # AT_PHDR is nonzero on ordinary exec of this PT_PHDR ELF. The kernel
    # supplies at least one non-AT_NULL entry. Each V3_ key differs at byte
    # zero from GLIBC_TUNABLES and each alias. Consequently the zeroed nine
    # 24-byte alias records are never installed and each final test sees zero.
    require("PHDR" in output("readelf","-Wl",image),"missing program headers")
    forced={0xe1ede5:False,0xe1ef17:True,0xe1ba20:False,0xe1ba28:False,
            0xe1ba72:True,0xe1ba8d:True,0xe1bad6:False,0xe1badb:True,0xe1bb6f:True}
    calls={0xa70cdb:0xd6b630,0xd6b67b:0xe1eda0,0xd6b687:0xe1b9c0}
    ordinary=set("xor mov movl movq movzwl movzbl movslq lea push pop add sub and orl movabs "
                 "cmp cmpq cmpb test shl shr cmovb nop nopl nopw xchg".split())
    work=[(ENTRY,())]
    reached=set()
    exits=set()
    while work:
        pc,stack=work.pop()
        if (pc,stack) in reached:
            continue
        reached.add((pc,stack))
        if pc==CPUID:
            exits.add(stack)
            continue
        require(pc in code.rows,f"startup escaped at {pc:x}")
        op,args=code.rows[pc]
        if pc in calls:
            require(op in ("addr32","call") and args.removeprefix("call ")==f"{calls[pc]:x}",
                    "unaccounted startup call")
            work.append((calls[pc],stack+(code.next_pc[pc],)))
        elif op=="ret":
            require(bool(stack),"unexpected outer return")
            work.append((stack[-1],stack[:-1]))
        elif op.startswith("j"):
            require(re.fullmatch(r"[a-f0-9]+",args),"unbounded indirect branch")
            if forced.get(pc,True):
                work.append((int(args,16),stack))
            if op!="jmp" and not forced.get(pc,False):
                work.append((code.next_pc[pc],stack))
        else:
            require(op in ordinary or (op=="rep" and args=="stos %rax,%es:(%rdi)") or
                    (op in ("cs","data16") and "nop" in args),f"unexpected startup instruction {pc:x} {op}")
            work.append((code.next_pc[pc],stack))
    pcs={pc for pc,_ in reached}
    require(exits=={(0xa70ce1,)} and set(forced)<=pcs and calls.keys()<=pcs,
            "incomplete startup CFG")
    return dict(entry=hex(ENTRY),end_exclusive=hex(CPUID),reachable_instruction_sites=len(pcs)-1,
                syscalls=[],indirect_calls=[],tunables_aliases=aliases)


def classify_trace(lines,policy):
    # Require complete strace output through the policy open. The tested
    # transaction aborts there, so this replay never opens a network socket.
    calls=[]
    maps_fd=None
    saw_poll=False
    completed=False
    for line in lines:
        m=re.fullmatch(r"(\w+)\((.*)\)\s+=\s+(.+)",line)
        require(m is not None,"unrecognized syscall or asynchronous event before policy open")
        name,args,result=m.groups()
        calls.append(name)
        if name=="execve":
            require(len(calls)==1 and result=="0","unexpected additional exec")
        elif name=="openat":
            path=re.match(r'AT_FDCWD(?:<[^>]*>)?, "([^"]+)", O_RDONLY\|O_CLOEXEC$',args)
            require(path is not None,"unexpected bootstrap open flags")
            if path[1]==policy:
                require(result.startswith("-1 ENOENT"),"synthetic policy unexpectedly exists")
                completed=True
                break
            require(path[1]=="/proc/self/maps" and maps_fd is None,"unexpected bootstrap file")
            opened=re.match(r"(\d+)</proc/\d+/maps>$",result)
            require(opened is not None and int(opened[1])>2,"different maps descriptor")
            maps_fd=opened[1]
        elif name in ("read","fstat","close"):
            require(maps_fd is not None and re.match(rf"{maps_fd}</proc/\d+/maps>(?:,|$)",args),
                    "unexpected descriptor data access before policy")
            if name=="close":
                maps_fd=None
        elif name=="poll":
            require(not saw_poll and re.fullmatch(
                r"\[\{fd=0<pipe:\[\d+\]>, events=0\}, \{fd=1<[^>]+>, events=0\}, "
                r"\{fd=2<[^>]+>, events=0\}\], 3, 0",args) and
                result=="1 ([{fd=0, revents=POLLHUP}])", "unexpected stdio readiness probe")
            saw_poll=True
        elif name=="readlinkat":
            require(re.match(r'AT_FDCWD(?:<[^>]*>)?, "/proc/self/exe", ',args),"different executable link")
        elif name=="mmap":
            require(args.startswith("NULL, ") and "MAP_PRIVATE|MAP_ANONYMOUS" in args and args.endswith(", -1, 0"),
                    "unexpected file-backed mapping")
        elif name=="prlimit64":
            require(args.startswith("0, RLIMIT_STACK, NULL,"),"unexpected resource lookup")
        else:
            require(name in {"brk","arch_prctl","set_tid_address","set_robust_list","rseq","getrandom",
                             "mprotect","rt_sigaction","sched_getaffinity","sigaltstack","gettid"},
                    f"unexpected syscall {name}")
    require(completed and saw_poll and maps_fd is None and "read" in calls,
            "missing normal maps/stdio/policy boundary")
    return calls


def trace_prefix(image):
    contents=[bytes([64])+b"What is 2 + 2?".ljust(64,b" "),bytes([65])+b"x"*64]
    result=[]
    with TemporaryDirectory() as tmp:
        policy=str(Path(tmp)/"absent-policy")
        for record in contents:
            trace=Path(tmp)/"syscalls"
            reader,writer=os.pipe()
            with os.fdopen(reader,"rb",buffering=0) as source:
                with os.fdopen(writer,"wb",buffering=0) as pipe:
                    require(pipe.write(record)==65,"incomplete input")
                env=dict(zip(KEYS,["/guest/notice","123456789","0","genuine","7"]))
                tracer=shutil.which("strace")
                require(tracer,"strace is required for --probe")
                run=subprocess.run([tracer,"-qq","-f","-yy","-s","256","-o",trace,image,
                                    policy,"127.0.0.1:1","2"],stdin=source,stdout=subprocess.PIPE,
                                   stderr=subprocess.PIPE,env=env,timeout=15)
                require(run.returncode==1 and source.read()==record,"failed boundary or consumed private stdin")
            raw=trace.read_text().splitlines()
            # -f annotates each row with its PID even for a single process.
            marks=[re.match(r"^(\d+)\s+(.*)$",s) for s in raw]
            require(all(marks) and len({m[1] for m in marks})==1,"unexpected traced child")
            result.append(classify_trace([m[2] for m in marks],policy))
    return result


def check(image):
    require(sha256(image.read_bytes()).hexdigest()==DIRECT_CLIENT,"different enrolled client")
    return audit(image)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image",type=Path)
    parser.add_argument("--probe",action="store_true")
    args=parser.parse_args()
    result=check(args.image)
    if args.probe:
        result["host_probe_syscalls_to_policy_open"]=trace_prefix(args.image)
    print(json.dumps(result,sort_keys=True))
