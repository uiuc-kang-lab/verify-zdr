"""Resolve the normal cancellation class for protected sender and recipient socket I/O."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

from check_recipient_completion_order import output, require
from check_recipient_process_wait import BLOCKING
from check_recipient_wait_runtime import Code, LIBC
from check_recipient_stream_dialogue import check as dialogue

LOADER = "8642358c60bdf4579911381070c69cc7b1a447809b73d483ce799c4421609d21"


def flag_writers(guest_libc):
    dis = output("objdump","-dw","--no-show-raw-insn",guest_libc)
    refs = re.findall(r"^[ \t]*([0-9a-f]+):[ \t]+(\S+)[ \t]+([^#\n]+)# (1ed100|1e4e00) ",dis,re.M)
    flag = [(int(pc,16),op,args.strip()) for pc,op,args,addr in refs if addr == "1ed100"
            and not (op == "cmpb" or (op=="movzbl" and re.fullmatch(r"0x[0-9a-f]+\(%rip\),%[a-z0-9]+",args.strip())))]
    require(flag == [(0x9135a,"movb","$0x0,0x15bd9f(%rip)"),
                     (0x930b0,"movb","$0x0,0x15a049(%rip)"),(0x15fd01,"mov","%bl,0x8d3f9(%rip)")],
            "different directly addressed writes to single-thread flag")
    require([int(pc,16) for pc,_,_,addr in refs if addr=="1e4e00"] == [0x930a9,0x15fcea],
            "different libc references to public flag pointer")


def check(origin,libc,loader,kernel):
    require(sha256(loader.read_bytes()).hexdigest()==LOADER and sha256(origin.read_bytes()).hexdigest()==BLOCKING
            and sha256(libc.read_bytes()).hexdigest()==LIBC,"different measured runtime")
    ld = Code(loader,[(0x1f00,0x1f63),(0x11ec0,0x11efd),(0x125f0,0x12698),
                      (0x1ddfb,0x1de2d),(0x20527,0x20538),(0xd760,0xd778)])
    require(loader.read_bytes()[0x2aa55:0x2aa75] == b"GLIBC_PRIVATE\0__libc_early_init\0",
            "different loader early-init lookup")
    ld.operands([
        (0x2052e,"mov","$0x1,%esi"),(0x20533,"call","1f00"),
        (0xd764,"xor","%esi,%esi"),(0xd773,"call","1f00"),
        (0x1f0c,"mov","%esi,%ebp"),(0x1f0e,"lea","0x28b40(%rip),%rcx"),
        (0x1f1b,"lea","0x28b41(%rip),%rsi"),(0x1f29,"call","ba50"),
        (0x1f3e,"mov","(%rbx),%rdx"),(0x1f41,"add","0x8(%rax),%rdx"),
        (0x1f49,"movzbl","%bpl,%edi"),(0x1f4f,"jmp","*%rdx"),
        (0x12639,"xor","%eax,%eax"),(0x1263e,"lea","-0x940(%rbp,%rcx,1),%rdx"),
        (0x12646,"lea","0x8(%rdx),%rdi"),(0x1264a,"mov","%rdx,%rcx"),
        (0x1264d,"movq","$0x0,(%rdx)"),(0x12654,"movq","$0x0,0x938(%rdx)"),
        (0x1265f,"and","$0xfffffffffffffff8,%rdi"),(0x12663,"sub","%rdi,%rcx"),
        (0x12666,"add","$0x940,%ecx"),(0x1266c,"shr","$0x3,%ecx"),
        (0x1266f,"rep","stos %rax,%es:(%rdi)"),(0x12679,"mov","%rdx,%rdi"),
        (0x1267c,"call","11ec0"),(0x11ec7,"mov","%rdi,%rbx"),
        (0x11eef,"mov","%rax,0x8(%rbx)"),(0x11ef3,"mov","%rbx,%rax"),
        (0x1ddfb,"call","125f0"),(0x1de00,"mov","%rax,%rbx"),(0x1de0c,"mov","$0x1002,%edi"),
        (0x1de11,"mov","%rbx,%rsi"),(0x1de1b,"mov","$0x9e,%eax"),
        (0x1de23,"mov","%rbx,0x10(%rbx)"),(0x1de27,"syscall",""),
    ])
    syms = output("objdump","-T",libc)
    require(re.search(r"^0*15fcd0\s+.* GLIBC_PRIVATE __libc_early_init$",syms,re.M) and
            re.search(r"^0*92ab0\s+.* GLIBC_2.34\s+pthread_create$",syms,re.M),"different libc entries")
    require(re.search(r"^0*1e4e00\s+\w+ R_X86_64_GLOB_DAT\s+0*1ed100 __libc_single_threaded@@GLIBC_2.32 ",
                      output("readelf","-Wr",libc),re.M),"different public flag pointer")
    lc = Code(libc,[(0x92ab0,0x92af6),(0x93050,0x930c0),(0x15fcd0,0x15fd07),
                    (0x8f340,0x8f36d),(0x9a700,0x9a710)])
    lc.operands([(0x15fce3,"mov","%edi,%ebx"),(0x15fcf9,"mov","%bl,(%rax)"),
                 (0x15fd01,"mov","%bl,0x8d3f9(%rip)"),(0x92ae8,"cmpb","$0x0,0x15a611(%rip)"),
                 (0x92aef,"jne","93050"),(0x930b0,"movb","$0x0,0x15a049(%rip)"),
                 (0x930b7,"movb","$0x0,(%rax)"),(0x930ba,"jmp","92af5"),
                 (0x8f34d,"mov","0x308(%rbx),%eax"),(0x8f353,"cmpb","$0x0,0x15dda6(%rip)"),
                 (0x8f35c,"test","$0x1,%al"),(0x8f360,"test","$0x10,%al"),
                 (0x9a702,"testb","$0x8,(%rdi)")])
    require(all(not op.startswith("j") for pc,(op,_) in lc.rows.items() if 0x93050<=pc<0x930b0),
            "new bypass of first pthread_create flag clear")
    flag_writers(libc)
    binary = output("objdump","-dw","--no-show-raw-insn",origin)
    def references(pattern, wanted):
        hits=[int(pc,16) for pc in re.findall(r"^\s*([0-9a-f]+):[^\n]*"+pattern,binary,re.M)]
        require(hits==wanted,f"different native call references for {pattern}")
    references(r"# 538908 ",[0x1aa80a,0x1aab81,0x1aaedb])
    references(r"# 538e58 ",[0x4915f2])
    references(r"# 539c38 ",[0x4c87d0])
    for name,address,sites in [("pthread_create@plt",0x4c87d0,[0x2dd274]),
            ("ossl_crypto_thread_native_spawn",0x2dd220,[0x2dd5b4]),
            ("ossl_crypto_thread_native_start",0x2dd540,[0x2dd862]),
            ("ossl_crypto_thread_start",0x2dd7f0,[0x3e7a09])]:
        references(r"(?:call|jmp)\s+"+f"{address:x} <{name}>",sites)
    symbols = output("nm","-nSC",origin)
    for start, target, part in [(0x1aa5f0,0x1aa80a,"relay::forward"),
                                (0x1aa950,0x1aab81,"pipeline::stage_slots"),
                                (0x1aacd0,0x1aaedb,"relay::Relay>::start"),
                                (0x3e7680,0x3e7a09,"kdf_argon2_derive")]:
        symbol = re.search(rf"^0*{start:x} ([0-9a-f]+) [tT] (.*)$",symbols,re.M)
        require(symbol and start <= target < start + int(symbol[1],16) and part in symbol[2],
                "different pthread_create caller ownership")
    imports = output("readelf","-Wr",origin)
    require(not re.search(r"R_X86_64_RELATIVE +(?:2dd220|2dd540|2dd7f0|4c87d0)$",imports,re.M),
            "address-taken OpenSSL spawn helper")
    require(re.search(r"^0*538908\s+\w+ R_X86_64_RELATIVE\s+491510$",imports,re.M) and
            re.search(r"^0*538e58\s+\w+ R_X86_64_GLOB_DAT.* pthread_create@GLIBC_2.34 ",imports,re.M) and
            not re.search(r" (?:pthread_setcancelstate|pthread_cancel|pthread_exit|__libc_single_threaded)@",imports),
            "different origin cancellation imports")
    for address,target in [(0x1ac079,0x1a7dc0),(0x1ac563,0x1a3460),(0x1ac62b,0x1a7410),
                           (0x1a3d15,0x1a9980),(0x1a9b51,0x19e9b0),(0x19e9e9,0x1aacd0)]:
        require(re.search(rf"^\s*{address:x}:\s+call\s+{target:x} ",binary,re.M),"different origin role call")
    costs = dialogue(origin,libc,kernel)
    count = costs["endpoint_cost_at_constant_state"]
    total = count["enabled"] + count["single_thread"]
    require(total == 1845 and total == 205*costs["calls_per_endpoint"], "different ordinary dialogue count")
    return dict(sender="enabled",recipient_child="single_thread",ack_pair=205,nine_frame_pair=total)


def probe(libc,loader):
    require(sha256(libc.read_bytes()).hexdigest()==LIBC and sha256(loader.read_bytes()).hexdigest()==LOADER,
            "different probe runtime")
    with TemporaryDirectory() as tmp:
        dest = Path(tmp)
        local_ld = dest/"ld-linux-x86-64.so.2"
        shutil.copyfile(loader,local_ld)
        local_ld.chmod(0o755)
        (dest/"libc.so.6").symlink_to(libc.resolve())
        exe = dest/"probe"
        subprocess.run(["cc","-Wall","-Wextra","-Werror","-fPIC","-pie","-pthread",
            str(Path(__file__).with_name("recipient_thread_state_probe.c")),f"-Wl,--dynamic-linker,{local_ld}",
            f"-Wl,-rpath,{dest}","-o",exe],check=True)
        lines = subprocess.check_output([exe],env={},text=True,timeout=10).splitlines()
        require(lines == ["sender_start 1 0","created 0 0","joined 0 0","disabled 0 1","fresh_exec 1 0"],
                "different observed exec/create/join states")
        return lines


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("origin","libc","loader","kernel"):
        p.add_argument(name,type=Path)
    p.add_argument("--probe",action="store_true")
    args = p.parse_args()
    result = check(args.origin,args.libc,args.loader,args.kernel)
    if args.probe:
        result["host_pinned_runtime_probe"] = probe(args.libc,args.loader)
    print(json.dumps(result,sort_keys=True))
