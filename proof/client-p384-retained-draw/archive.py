"""Observe the selected public signature fixture at the concrete private CTR handoff."""
import hashlib
import importlib.util
import subprocess
from types import FunctionType

from execution import require
from import_replay import trace_rows
from provider import GENERATE, GET_PARAMS


def trace(args, runner, path, cpu, wire):
    cuts=(0x3ac6b0,0x444ef0,0x444fc0,0x444fd4,0x445004,GENERATE,0x445008,0x444f30,0x3ac6b4)
    proc=subprocess.run([args.qemu,"-cpu",cpu,"-one-insn-per-tb","-d","cpu,nochain","-dfilter",
                         ",".join(f"{p:#x}+4" for p in cuts),"-D",path,runner],
                        input=wire,capture_output=True,timeout=120)
    require((proc.returncode,proc.stdout,proc.stderr)==(1,b"",b""),"original archived signature verdict")
    cursor=0
    calls=0
    for pc,r in trace_rows(path):
        # The same provider also serves internal parent seed requests. Only
        # the exact EVP generate continuation belongs to this output block.
        if pc==GENERATE and r[30]!=0x445008: continue
        if cursor==0 and pc!=cuts[0]: continue
        require(pc==cuts[cursor],"out-of-order private generation")
        if cursor==0:
            buf=r[1]
            require((r[2],r[3])==(48,0),"private draw size and strength")
        elif cursor==1: require(r[8]==0x4ef3d4,"different lock")
        elif cursor==2:
            require(r[8]==GET_PARAMS,"different parameter callback")
            private=r[0]
        elif cursor==3: require(r[8]==65536,"different provider maximum")
        elif cursor in (4,5):
            require(tuple(r[i] for i in range(7))==(private,buf,48,0,0,0,0),"different private generate operands")
            if cursor==4: require(r[9]==0x4f0d20,"different CTR generate wrapper")
        elif cursor==6: require(r[0]==1,"provider rejected original operation")
        elif cursor==7: require(r[9]==0x4ef3dc,"different unlock")
        else: require(r[0]==1,"different private return status"); calls+=1
        cursor=(cursor+1)%len(cuts)
    require(cursor==0 and calls>0,"archived invocation lacks complete private draw")
    return dict(input_sha256=hashlib.sha256(wire).hexdigest(),single_block_calls=calls,
                advertised_maximum=65536,private_ctr_receives_original_buffer=True)


def run(args, root, work, client):
    # Reuse the exact original linked-image fixture, symbols and six canonical
    # archive inputs from the workspace article, with this observer installed.
    base=root/"proof/client-p384-blinding-reserve/observations.py"
    spec=importlib.util.spec_from_file_location("reserve_fixture",base)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    fn=module.archive
    selected=FunctionType(fn.__code__,fn.__globals__|{"trace":trace},fn.__name__,fn.__defaults__,fn.__closure__)
    return selected(args,root,work,client)
