"""Transfer the linked cache/logit allocator and initialization slices across service layouts."""
import re
import subprocess

from check_cache import instructions
from check_generate_resets import check as baseline_resets
from host_task_lifecycle import require


def view(image,start,end,code):
    rows=[]
    for pc,(nxt,raw) in code.items():
        if not start<=pc<end:
            continue
        operation,_,comment=raw.partition("#")
        op,*rest=operation.split(maxsplit=1)
        args=rest[0].strip().split(" <")[0] if rest else ""
        reference=None
        if "(%rip)" in args:
            disp,=re.findall(r"(-?0x[0-9a-f]+)\(%rip\)",args)
            dest=nxt+int(disp,16)
            require(int(comment.split()[0],16)==dest,"invalid ELF reference")
            args=args.replace(disp+"(%rip)","REF")
            if dest in image.slots:
                value=image.slots[dest]
                require(value in image.names,"unbound linked workspace callee")
                reference=("slot",image.names[value])
            else:
                label=re.fullmatch(r"\s*[0-9a-f]+ <([^>]+)>\s*",comment)
                require(label is not None,"unidentified workspace data")
                name=label[1]
                reference=("direct",name)
                if name in ("__malloc_size_classes","debruijn32.3108"):
                    count=96 if name=="__malloc_size_classes" else 32
                    reference+= (image.data(".rodata",dest,count),)
        elif (op.startswith("j") or op=="call") and not args.startswith("*"):
            dest=int(args,16)
            if min(code)<=dest<=max(code):
                reference=("local",dest-min(code))
            else:
                require(dest in image.names,"unresolved workspace call")
                reference=("external",image.names[dest])
            args="REF"
        rows.append((pc-start,nxt-pc,op,args,reference))
    require(rows and rows[0][0]==0 and rows[-1][0]+rows[-1][1]==end-start,
            "incomplete workspace instruction interval")
    return rows


def transfer(old,new):
    # Include complete allocator routines. From LinuxPlatform::session include
    # the placement/field construction interval checked by baseline_resets.
    pairs=((0x21970,0x1f1c0,0x2252d-0x21970,0x2264c-0x21970),
           (0x27030,0x2aa10,0,None),(0x53b20,0x54390,0,None),
           (0x50ef0,0x51760,0,None),(0x23b58,0x235e8,0,None),
           (0x7ad90,0x7b600,0,None),(0xac1a7,0xaca17,0,None),
           (0xac27d,0xacaed,0,None),(0xad5f9,0xade69,0,None),
           (0xae254,0xaeac4,0,None))
    def spans(image):
        return {(int(a,16),n):int(length,16) for a,length,n in re.findall(
            r"^([0-9a-f]+) ([0-9a-f]+) [tTwW] (.+)$",
            subprocess.check_output(["nm","-nS",image.path],text=True),re.M)}
    def code(image,spans,pc,name):
        end=pc+spans[pc,name]
        raw=subprocess.check_output(["objdump","-dw",f"--start-address={pc}",f"--stop-address={end}",
                                     image.path],text=True)
        out={}
        for address,data,asm in re.findall(r"^\s*([0-9a-f]+):\t([0-9a-f ]+)\t([^\n]+)$",raw,re.M):
            at=int(address,16)
            require(at==pc,"noncontiguous allocator disassembly")
            pc+=len(bytes.fromhex(data))
            out[at]=(pc,asm)
        require(pc==end,"incomplete allocator disassembly")
        return end,out
    left_spans,right_spans=spans(old),spans(new)
    checked={}
    for a,b,lo,hi in pairs:
        name=old.names[a]
        require(new.names[b]==name,"different workspace/allocator symbol")
        a1,old_code=code(old,left_spans,a,name)
        b1,new_code=code(new,right_spans,b,name)
        require(a1-a==b1-b,"different workspace routine extent")
        end=hi if hi is not None else a1-a
        left=view(old,a+lo,a+end,old_code)
        right=view(new,b+lo,b+end,new_code)
        require(left==right,f"changed workspace dependency {name} at "+
                str(next(((x,y) for x,y in zip(left,right) if x!=y),"width")))
        if b==0x2aa10:
            # Redirect the allocation slot without changing the CALL encoding.
            nxt,asm=new_code[b+(0x270c0-0x27030)]
            operand,=re.findall(r"(-?0x[0-9a-f]+)\(%rip\)",asm)
            slot=nxt+int(operand,16)
            saved=new.slots[slot]
            require(new.names[saved].endswith("___rust_alloc_zeroed"),"different workspace allocator")
            try:
                new.slots[slot]=next(pc for pc,n in new.names.items() if n=="memset")
                require(view(new,b+lo,b+end,new_code)!=left,"accepted a substituted allocator")
            finally:
                new.slots[slot]=saved
        checked[f"{b:#x}"]=len(right)
    entry,=[n for n in old.functions if n.endswith("9v3_decode8generate")]
    require(baseline_resets(old,instructions(old.path,entry,"T"))==86,"different original reset cost")
    return checked
