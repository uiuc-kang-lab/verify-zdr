"""Inspect public startup choices at the first Rust application instruction of an enrolled client."""
import argparse
import ctypes
import json
import os
import signal
from pathlib import Path

from startup_count_grants import CONT, TRACEME, hwbreak, image_fd, ip, ptrace, quiesce, require, trap

RUST_MAIN=0xa79a40
NEED_ALTSTACK=0xeb8c58
SCALAR_MEMPCPY=0xdc6200
SCALAR_STRCHRNUL=0xdcfa60


def observe(client):
    fd=image_fd(client)
    child=os.fork()
    if child==0:
        try:
            signal.signal(signal.SIGSEGV,signal.SIG_DFL)
            signal.signal(signal.SIGBUS,signal.SIG_DFL)
            ptrace(TRACEME,0)
            os.kill(os.getpid(),signal.SIGSTOP)
            os.execve(fd,["/opt/v3/nitro-framed-client"],{})
        finally:
            os._exit(120)
    try:
        base=quiesce(child,fd)
        hwbreak(child,0,base+RUST_MAIN)
        hwbreak(child,7,1)
        ptrace(CONT,child)
        trap(child,4)
        require(ip(child)==base+RUST_MAIN,"different Rust application entry")
        with open(f"/proc/{child}/mem","rb",buffering=0) as mem:
            def word(offset,width):
                data=os.pread(mem.fileno(),width,base+offset)
                require(len(data)==width,"incomplete public runtime word")
                return int.from_bytes(data,"little")
            need=word(NEED_ALTSTACK,1)
            require(need==1,"different stack-overflow handler initialization")
            mempcpy=word(0xeacb80,8)-base
            strchrnul=word(0xeacb90,8)-base
            require(0<mempcpy<0xeb0000 and 0<strchrnul<0xeb0000,"unexpected IFUNC image offset")
            leaf=word(0xeb8c30,8)
            tree=dict(height=word(0xeb8c38,8),size=word(0xeb8c40,8))
            if leaf:
                regs=(ctypes.c_ulonglong*27)()
                ptrace(12,child,ctypes.addressof(regs))  # PTRACE_GETREGS, x86-64 user_regs_struct
                tree["first_key_from_fs"]=word(leaf-base+8,8)-regs[21]
                tree["leaf_size"]=word(leaf-base+0x21a,2)
            aux=word(0xebe5c8,8)
            aux_keys=[]
            while 51 not in aux_keys:
                require(len(aux_keys)<64,"missing signal-stack auxiliary entry")
                kind=word(aux-base+len(aux_keys)*16,8)
                require(kind!=0,"signal-stack auxiliary entry absent")
                aux_keys.append(kind)
            return dict(main_thread_id=word(0xeb8c00,8),aux_prefix=aux_keys,guard_registry=tree,
                        page_size=word(0xeb8c60,8),min_signal_stack=word(0xebe5f0,8),
                        aux_min_signal_stack=word(aux-base+len(aux_keys)*16-8,8),
                        rust_main=hex(RUST_MAIN),need_altstack=need,mempcpy=hex(mempcpy),
                        strchrnul=hex(strchrnul),scalar_mempcpy=mempcpy==SCALAR_MEMPCPY,
                        scalar_strchrnul=strchrnul==SCALAR_STRCHRNUL)
    finally:
        os.kill(child,signal.SIGKILL)
        os.waitpid(child,0)
        os.close(fd)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    print(json.dumps(observe(cli.parse_args().client),indent=2))
