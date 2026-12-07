"""Bind the symbolic derivation route to the original archived private draws."""
import hashlib
import importlib.util
import subprocess
from types import FunctionType
from execution import require
from import_replay import trace_rows
from mix import CHAIN,DF_INPUT_SITES


def trace(args,runner,path,cpu,wire):
    begin=0x4f240c
    positions=(0x445004,begin,0x4ef73c,0x4f2660,0x4f2c48,0x4f2c68,0x4f0348,0x4f2e1c,
               *(pc-4 for pc in DF_INPUT_SITES),*(pc-4 for pc in CHAIN),0x4f2614)
    run=subprocess.run([args.qemu,"-cpu",cpu,"-one-insn-per-tb","-d","cpu,nochain",
                        "-dfilter",",".join(f"{p:#x}+4" for p in positions),"-D",path,runner],
                       input=wire,capture_output=True,timeout=150)
    require((run.returncode,run.stdout,run.stderr)==(1,b"",b""),"baseline archive signature result")
    rows=list(trace_rows(path))
    [(start,private,buf)]=[(i,r[0],r[1]) for i,(pc,r) in enumerate(rows) if pc==0x445004 and r[9]==0x4f0d20 and r[2]==48]
    [(at,reg)]=[(i,r) for i,(pc,r) in enumerate(rows[start:],start)
                if pc==begin and r[0]==private and r[30]==0x4f0348]
    [(end,done)]=[(i,r) for i,(pc,r) in enumerate(rows[at:],at) if pc==0x4f0348 and r[19]==private]
    require(reg[1]!=0 and reg[2]==32 and all(reg[j]==0 for j in range(3,7)) and done[0]==1,
            "different original parent seed handoff")
    [(pos,gen)]=[(i,r) for i,(pc,r) in enumerate(rows[end:],end)
                if pc==0x4ef73c and r[0]==private and r[1]==buf]
    require(gen[8]==0x4f1fa8 and gen[2]==48,"successful reseed did not precede same output")
    body=rows[at+1:end];observed=[pc for pc,r in body]
    expected=[0x4f2614,0x4f2660,*(p-4 for p in DF_INPUT_SITES),0x4f2e1c,
              *(p-4 for p in CHAIN),0x4f2c48,0x4f2c68]
    require(observed==expected,"different original 32-byte derivation route: "+str([hex(i) for i in observed]))
    regs={pc:r for pc,r in body}
    require(regs[0x4f2660][8]!=0 and regs[0x4f2614][4]==48
            and all(regs[p-4][4]==48 for p in DF_INPUT_SITES) and all(regs[p-4][4]==16 for p in CHAIN),
            "different native derivation lengths")
    require(regs[0x4f2e1c][3]==regs[CHAIN[0]-4][1] and regs[0x4f2c48][3]==regs[0x4f2c68][3],
            "different key storage for expander or installed contexts")
    return {"input_sha256":hashlib.sha256(wire).hexdigest(),"seed_bytes":32,"derivation_function":True,
            "old_counter_blocks":3,"bcc_rounds":4,"bcc_blocks_per_round":3,"expansion_blocks":3,
            "selected_final_rekeys":2,"subsequent_child_draw_bytes":48}


def run(args,root,work,client):
    source=root/"proof/client-p384-blinding-reserve/observations.py"
    spec=importlib.util.spec_from_file_location("native_archive",source)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    fn=module.archive
    return FunctionType(fn.__code__,fn.__globals__|{"trace":trace},fn.__name__,fn.__defaults__,fn.__closure__)(args,root,work,client)
