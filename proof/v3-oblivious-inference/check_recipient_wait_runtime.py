"""Replay the fresh successful blocking child-wait callees in the measured origin and guest libc."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import struct
import subprocess
from tempfile import TemporaryDirectory

from check_recipient_completion_order import output, require
from check_recipient_process_wait import BLOCKING, blocking_body

LIBC = "cc7377e8816cefadbb4ee083f5387f67a4a883d90bc273160842a6ac075af662"


class Code:
    def __init__(self, binary, extents):
        self.rows = {}
        self.next_pc = {}
        for lo, hi in extents:
            listing = output("objdump", "-dw", "--no-show-raw-insn",
                             f"--start-address={lo}", f"--stop-address={hi}", binary)
            block = {int(pc,16): (op, args.strip().split(" <")[0]) for pc,op,args in re.findall(
                r"^\s*([0-9a-f]+):\s+(\S+)[ \t]*(.*)$", listing, re.M)}
            self.rows.update(block)
            pcs = list(block)
            self.next_pc.update(zip(pcs, pcs[1:]))

    def operands(self, checks):
        for pc, op, prefix in checks:
            have, args = self.rows[pc]
            require(have == op and args.startswith(prefix), f"unexpected {pc:x}: {have} {args}")

    def path(self, pc, choices, calls=(), syscalls=(), indirect=None):
        """Trace through direct jumps/returns. Calls are charged by the caller separately."""
        seen = set()
        branches = set()
        jumps = set()
        actual_calls = []
        actual_syscalls = []
        while pc not in seen:
            seen.add(pc)
            op, args = self.rows[pc]
            if op == "ret":
                break
            if op == "jmp":
                if args.startswith("*"):
                    require(indirect and pc in indirect, "unclassified indirect jump")
                    jumps.add(pc)
                    pc = indirect[pc]
                else:
                    pc = int(args.split()[0], 16)
                continue
            if op.startswith("j"):
                require(pc in choices, f"unclassified branch {pc:x}")
                branches.add(pc)
                expected, take = choices[pc]
                require(op == expected, "different conditional branch")
                if take:
                    pc = int(args.split()[0],16)
                    continue
            elif op == "call":
                actual_calls.append(pc)
            elif op == "syscall":
                actual_syscalls.append(pc)
            pc = self.next_pc[pc]
        else:
            raise ValueError("unexpected back edge")
        require(branches == choices.keys() and jumps == set(indirect or {}), "unused branch class")
        require(actual_calls == list(calls) and actual_syscalls == list(syscalls),
                "different dynamic calls or syscalls")
        return len(seen)


def runtime(origin, libc):
    r = Code(origin, [(0x499150,0x4991ad),(0x49eb90,0x49ecf1),(0x490c80,0x490ecd)])
    c = Code(libc, [(0x10e6a0,0x10e6d3),(0x103d70,0x103dca),(0x8f340,0x8f3fa),
                    (0x9a700,0x9a72f),(0xdbc00,0xdbc7f),(0xfa4f0,0xfa537)])
    symbols = output("objdump","-T",libc)
    reloc = output("readelf","-Wr",origin)
    for slot, addr, name in [(0x5385f0,0x10e6a0,"syscall"),(0x538678,0x103d70,"ppoll"),
                             (0x538670,0xdbc00,"clock_gettime"),(0x539550,0xfa530,"waitpid"),
                             (0x5394d8,0xfa510,"waitid")]:
        match = re.search(rf"^0*{slot:x}\s+\w+ R_X86_64_GLOB_DAT\s+\w+ {name}@(GLIBC_[\d.]+) \+", reloc, re.M)
        require(match and re.search(rf"^0*{addr:x}\s+.*\s{re.escape(match[1])}\s+{name}$",symbols,re.M),
                f"different imported symbol {name}")
    require(re.search(r"^0*1ed100\s+.* __libc_single_threaded$",symbols,re.M), "different thread flag")
    require(re.search(r"^0*1e4ec0\s+\w+ R_X86_64_GLOB_DAT\s+\w+ _rtld_global_ro@GLIBC_PRIVATE ",
                      output("readelf","-Wr",libc),re.M), "different vDSO dispatch base")

    c.operands([
        (0x10e6a0,"mov","%rdi,%rax"),(0x10e6a3,"mov","%rsi,%rdi"),(0x10e6a6,"mov","%rdx,%rsi"),
        (0x10e6b9,"cmp","$0xfffffffffffff001,%rax"),
        (0x103d84,"test","%rdx,%rdx"),(0x103da4,"push","$0x10f"),(0x103da9,"call","8f3c0"),
        (0x103db5,"sub","%fs:0x28,%rdx"),(0xfa530,"xor","%ecx,%ecx"),(0xfa532,"jmp","fa4f0"),
        (0xfa4fd,"push","$0x3d"),(0xfa502,"call","8f3c0"),(0xfa51b,"push","$0xf7"),(0xfa526,"call","8f3c0"),
        (0x8f3c4,"push","0x18(%rsp)"),(0x8f3c8,"call","8f340"),(0x8f3cf,"cmp","$0xfffffffffffff000,%rax"),
        (0x8f34d,"mov","0x308(%rbx),%eax"),(0x8f353,"cmpb","$0x0,0x15dda6(%rip)"),
        (0x8f35c,"test","$0x1,%al"),(0x8f360,"test","$0x10,%al"),(0x8f383,"call","9a700"),
        (0x8f390,"cmp","$0xfffffffffffffffc,%rax"),(0x8f3a0,"mov","0x10(%rsp),%rax"),
        (0x9a702,"testb","$0x8,(%rdi)"),(0x9a70e,"mov","%rsi,%rax"),
        (0xdbc00,"mov","0x1092b9(%rip),%rax"),(0xdbc07,"mov","0x300(%rax),%rax"),
        (0xdbc17,"call","*%rax"),(0xdbc28,"mov","$0xe4,%eax"),
    ])
    r.operands([
        (0x49915e,"mov","0x10(%rsi),%edi"),(0x499168,"cmp","$0xffffffff,%edi"),
        (0x49917d,"call","49eb90"),(0x499182,"cmpl","$0x1,-0x20(%rbp)"),
        (0x49eba7,"cmpl","$0x1,(%rsi)"),(0x49ebbe,"cmpl","$0xffffffff,0xc(%r14)"),
        (0x49ec17,"xor","%edx,%edx"),(0x49ec19,"call","*0x9a931(%rip)"),
        (0x49ebcd,"mov","$0x4,%edx"),(0x49ebd2,"call","490c80"),
        (0x490cd9,"mov","0xa87f8(%rip),%r15"),(0x490cf0,"mov","$0x3,%edi"),
        (0x490d02,"call","*%r15"),(0x490d59,"dec","%ecx"),(0x490d6a,"lea","-0x3721a1(%rip),%rdx"),
        (0x490d71,"movslq","(%rdx,%rcx,4),%rcx"),(0x490d75,"add","%rdx,%rcx"),
        (0x490d7c,"jmp","*%rcx"),(0x490e37,"shl","$0x8,%eax"),
    ])
    # The pinned executable's read-only PT_LOAD has identical virtual/file
    # offsets here. CLD_EXITED is index zero after the decrement.
    table = 0x11ebd0
    require(re.search(r"LOAD\s+0x000000 0x0000000000000000 .*?0x19d8bc 0x19d8bc R ",
                      output("readelf","-lW",origin)), "different jump-table load segment")
    target = table + struct.unpack_from("<i",origin.read_bytes(),table)[0]
    require(target==0x490e37,"different normal-exit dispatch")

    syscall = c.path(0x10e6a0,{0x10e6bf:("jae",False)},syscalls=[0x10e6b7])
    ppoll = c.path(0x103d70,{0x103d87:("je",False),0x103dbe:("jne",False)},calls=[0x103da9])
    wait4 = c.path(0xfa530,{},calls=[0xfa502])
    waitid = c.path(0xfa510,{},calls=[0xfa526])
    normalize = c.path(0x8f3c0,{0x8f3d5:("ja",False)},calls=[0x8f3c8])
    # Nonnegative syscall return. Cancellation dispatch and the arch window
    # are distinct for a live multithreaded caller with cancellation enabled.
    early = [
        {0x8f35a:("jne",True)},
        {0x8f35a:("jne",False),0x8f35e:("jne",True)},
        {0x8f35a:("jne",False),0x8f35e:("jne",False),0x8f362:("jne",True)},
    ]
    cancel = [normalize + c.path(0x8f340,choices,syscalls=[0x8f3a5]) for choices in early]
    full = {0x8f35a:("jne",False),0x8f35e:("jne",False),0x8f362:("jne",False),0x8f394:("je",False)}
    arch = c.path(0x9a700,{0x9a705:("jne",False)},syscalls=[0x9a72c])
    cancel.append(normalize + c.path(0x8f340,full,calls=[0x8f383]) + arch)
    vdso = c.path(0xdbc00,{0xdbc11:("je",False),0xdbc1b:("jne",False)},calls=[0xdbc17])
    fallback = c.path(0xdbc00,{0xdbc11:("je",True),0xdbc31:("jne",False)},syscalls=[0xdbc2d])
    child = r.path(0x499150,{0x49916b:("je",True),0x499186:("jne",True)},calls=[0x49917d])
    via_pid = r.path(0x49eb90,{0x49ebaa:("jne",True),0x49ebc3:("je",True),0x49ec22:("jne",True)},calls=[0x49ec19])
    via_fd = r.path(0x49eb90,{0x49ebaa:("jne",True),0x49ebc3:("je",False),
                        0x49ebdb:("je",True),0x49ec65:("je",False)},calls=[0x49ebd2])
    decoded = r.path(0x490c80,{0x490d08:("jne",True),0x490d4d:("je",False),0x490d5e:("ja",False)},
                     calls=[0x490d02],indirect={0x490d7c:target})
    return dict(pidfd_open_adapter=syscall, ppoll=ppoll, waitpid_wait4=wait4, waitid=waitid,
                cancellation=dict(zip(["single_thread","disabled","exiting","enabled"],cancel)),
                clock_vdso_dispatch=vdso, clock_syscall=fallback, child_wait=child,
                fresh_waitpid=via_pid, fresh_pidfd=via_fd, pidfd_normal_exit_decode=decoded)


def controls(origin, libc):
    # Bypass only the top-level hash gate and exercise the semantic checker on
    # modified copies. Both referenced text instructions use identical VMA /
    # file offsets in libc's pinned executable LOAD segment.
    require(re.search(r"LOAD\s+0x028000 0x0000000000028000 .*?0x16287d 0x16287d R E ",
                      output("readelf","-lW",libc)),
            "unexpected libc mapping")
    with TemporaryDirectory() as tmp:
        for image,at,old,new in [(libc,0xfa4fe,b"\x3d",b"\x3c"),
                                 (origin,0x11ebd0,struct.pack("<i",0x490e37-0x11ebd0),
                                  struct.pack("<i",0x490e30-0x11ebd0))]:
            data=image.read_bytes()
            require(data[at:at+len(old)]==old,"stale runtime control")
            dest=Path(tmp)/"changed"
            dest.write_bytes(data[:at]+new+data[at+len(old):])
            try:
                runtime(dest if image==origin else origin, dest if image==libc else libc)
            except ValueError:
                continue
            raise ValueError("undetected runtime control at "+hex(at))


def loader_dispatch(loader):
    require(sha256(loader.read_bytes()).hexdigest()=="8642358c60bdf4579911381070c69cc7b1a447809b73d483ce799c4421609d21",
            "different guest loader")
    require(loader.read_bytes()[0x2bdf7:0x2bdf7+21]==b"__vdso_clock_gettime\0","wrong clock symbol")
    require(re.search(r"^0*35aa0\s+.*_rtld_global_ro$",output("objdump","-T",loader),re.M),
            "different loader dispatch table")
    code=Code(loader,[(0x1fad7,0x1fb2c)])
    code.operands([(0x1fad7,"lea","0xc319(%rip),%rdi"),(0x1fae9,"call","*0x16311(%rip)"),
                   (0x1fb01,"test","%rdx,%rdx"), (0x1fb25,"mov","%rax,0x16274(%rip)")])
    return "__vdso_clock_gettime via _rtld_global_ro+0x300"


def check(origin, libc, bzimage=None, loader=None):
    require(sha256(origin.read_bytes()).hexdigest()==BLOCKING,"different origin")
    require(sha256(libc.read_bytes()).hexdigest()==LIBC,"different guest libc")
    result = runtime(origin,libc)
    create,wrapper,ready,_,_,_ = blocking_body(origin)
    common = create + wrapper + ready + result["pidfd_open_adapter"] + result["ppoll"] + result["child_wait"]
    base = common + result["clock_vdso_dispatch"]
    via_pid = base + result["fresh_waitpid"] + result["waitpid_wait4"]
    via_fd = base + result["fresh_pidfd"] + result["pidfd_normal_exit_decode"] + result["waitid"]
    active = 2 * result["cancellation"]["enabled"]
    result.update(one_child_enabled_before_vdso=dict(waitpid=via_pid+active, pidfd=via_fd+active))
    require((via_pid+active,via_fd+active)==(321,375),"different ordinary linked cost")
    require(list(result["cancellation"].values())==[19,21,23,50],"different syscall cancellation cost")
    constants = dict(CONSTRUCTOR=create, WRAPPER=wrapper, READABLE=ready,
                     OPEN_SYSCALL=result["pidfd_open_adapter"], PPOLL=result["ppoll"],
                     WAITPID=result["waitpid_wait4"], WAITID=result["waitid"],
                     VDSO_DISPATCH=result["clock_vdso_dispatch"], CLOCK_SYSCALL=result["clock_syscall"],
                     CHILD_WAIT=result["child_wait"], FRESH_WAITPID=result["fresh_waitpid"],
                     FRESH_PIDFD=result["fresh_pidfd"], NORMAL_EXIT=result["pidfd_normal_exit_decode"],
                     SINGLE=result["cancellation"]["single_thread"], DISABLED=result["cancellation"]["disabled"],
                     EXITING=result["cancellation"]["exiting"], ENABLED=result["cancellation"]["enabled"])
    ledger = Path(__file__).with_name("recipient_wait_runtime.rs").read_text()
    require({k:int(v) for k,v in re.findall(r"pub const (\w+):u64 = (\d+);",ledger)}==constants,
            "different Verus wait ledger")
    controls(origin,libc)
    if loader:
        result["clock_lookup"]=loader_dispatch(loader)
    if bzimage:
        from check_guest_vdso_clock import audit, extract, enrolled_elf
        weights = audit(extract(enrolled_elf(bzimage)))
        base = weights["ENTRY"] + weights["USE_DELTA"] + weights["FINISH"]
        result["vdso_stable_tsc_before_timestamp_site"] = base + weights["TSC"]
        result["vdso_stable_pvclock_before_timestamp_site"] = base + weights["PV"]
        result["vdso_successful_kernel_fallback"] = weights["ENTRY"] + weights["UNSUPPORTED"]
    return result


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("origin",type=Path)
    cli.add_argument("libc",type=Path)
    cli.add_argument("--bzimage",type=Path)
    cli.add_argument("--loader",type=Path)
    cli.add_argument("--verus",type=Path)
    args = cli.parse_args()
    if args.verus:
        with TemporaryDirectory() as tmp:
            here=Path(__file__).resolve().parent
            entry=Path(tmp)/"lib.rs"
            entry.write_text("".join(f'#[path="{here / (module + ".rs")}"] mod {module};\n'
                                     for module in ["guest_vdso_count","recipient_wait_runtime"]))
            subprocess.run([str(args.verus),"--edition=2021","--crate-type","lib","--no-cheating",
                            "--triggers-mode","silent",str(entry)],cwd=tmp,check=True)
    print(json.dumps(check(args.origin,args.libc,args.bzimage,args.loader),indent=2))
