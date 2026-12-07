"""Compare the two pinned builds' native inference instructions and call edges."""
import argparse
import hashlib
from pathlib import Path
import re

from check_embedding import SERVICE as BASE
from check_stack_wipe import SERVICE as REVISED
from check_sqrt import disassemble, output


def symbols(path):
    return {int(m[1],16):m[2] for m in re.finditer(r"^([0-9a-f]+) [tT] (\S+)$",output("nm","-n",path),re.M)}


def relocations(path):
    return {int(m[1],16):int(m[2],16) for m in re.finditer(
        r"^([0-9a-f]+)\s+\S+\s+R_X86_64_RELATIVE\s+([0-9a-f]+)$",output("readelf","-Wr",path),re.M)}


def canonical(asm,start,end,syms,relocs):
    instruction,_,comment=asm.partition("#")
    op,*arguments=instruction.strip().split(maxsplit=1)
    args=arguments[0].split(" <",1)[0] if arguments else ""
    if "(%rip)" in args:
        target=int(comment.split()[0],16)
        if target in syms:
            dest=syms[target]
        elif target in relocs and relocs[target] in syms:
            dest=f"slot {target:x} -> {syms[relocs[target]]}"
        else:
            dest=f"data {target:x}"
        args=re.sub(r"-?0x[0-9a-f]+\(%rip\)",dest,args)
    elif (op=="call" or op.startswith("j")) and not args.startswith("*"):
        target=int(args,16)
        args=f"local {target-start}" if start<=target<end else syms[target]
    return op,args


def rodata(path):
    fields=next(line.split() for line in output("objdump","-h",path).splitlines()
                if len(line.split())>=6 and line.split()[1]==".rodata")
    size,base,offset=(int(fields[i],16) for i in (2,3,5))
    with path.open("rb") as f:
        f.seek(offset)
        return base,f.read(size)


def compare(old,new):
    for path,digest in ((old,BASE),(new,REVISED)):
        if hashlib.sha256(path.read_bytes()).hexdigest()!=digest:
            raise ValueError("wrong service identity")
    base,constants=rodata(old)
    new_base,new_constants=rodata(new)
    if new_base!=base:
        raise ValueError("different read-only data base")
    def equal_data(addr,size):
        off=addr-base
        if not 0<=off<=min(len(constants),len(new_constants))-size or constants[off:off+size]!=new_constants[off:off+size]:
            raise ValueError(f"different read-only input at {addr:x}")
    equal_data(0x4a75bc,262144*4)  # Complete rotary coefficient table.
    env=[(p,symbols(p),relocations(p)) for p in (old,new)]
    for suffix,kind in (
            ("8evaluateNCNvCsdUTkie3h6CB_13nitro_service3runs_0EBX_","t"),
            ("7decoderNtB4_7Decoder4step","T"),("12native_float3exp","T"),
            ("7decoder6matvec","t"),("7v3_wire12encode_reply","T"),("7v3_wire14decode_request","T"),
            ("9embedding4scan","T"),("11transformer4norm","t"),("17decoder_attention3run","T"),
            ("4sqrt5sqrtf","T"),("9v3_decode8generate","T")):
        views=[]
        for path,syms,relocs in env:
            start,end,code=disassemble(path,suffix,kind_expected=kind)
            views.append([(pc-start,nxt-pc,canonical(asm,start,end,syms,relocs))
                          for pc,(nxt,asm) in code.items()])
        if views[0]!=views[1]:
            raise ValueError(f"instruction comparison failed for {suffix}: "+
                             str(next(((a,b) for a,b in zip(*views) if a!=b),"different number of instructions")))
        for _,_,(op,args) in views[0]:
            m=re.search(r"data ([0-9a-f]+)",args)
            if m and op!="lea":
                equal_data(int(m[1],16),16)
        print(f"{suffix}: {len(views[0])} matching instruction sites")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("old",type=Path)
    cli.add_argument("new",type=Path)
    args=cli.parse_args()
    compare(args.old,args.new)
