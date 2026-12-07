"""Execute the original clock-comparison words, including signed-overflow edge timings."""
import hashlib
import struct
import subprocess
from check_primitive_vectors import build_linked_runner
from execution import Slice,require


def signed(n):
    return (n+(1<<63))%(1<<64)-(1<<63)


def run(args,work,image):
    original=Slice(image,0x4ef6c8).static(0x4ef6c8,16,5)
    words=struct.unpack("<4I",original)
    header=""".text
.global _start
_start:
    sub sp, sp, #32
    mov x0, #0
    mov x1, sp
    mov x2, #32
    mov x8, #63
    svc #0
    cmp x0, #32
    b.ne error
    ldp x25, x8, [sp]
    ldp x28, x26, [sp, #16]
"""
    tail="""
    mov x0, x26
    mov x8, #93
    svc #0
error:
    mov x0, #65
    mov x8, #93
    svc #0
"""
    asm=header+"".join(f"    .inst 0x{word:08x}\n" for word in words)+tail
    folder=work/"clock";folder.mkdir()
    runner=build_linked_runner(args.elf,folder,args.clang,args.lld,{},asm,hashlib.sha256(image).hexdigest())
    # Time values are public mathematical edge vectors. Include the case where
    # comparison of (now,last) requires a true signed overflow flag.
    hi=(1<<63)-1;lo=-(1<<63)
    edges=((0,0,1),(9,10,100),(10,9,100),(20,10,10),(21,10,10),
           (hi,lo,hi),(hi,lo+19,23),(lo,hi,hi),(-1,123,420),(123,-1,420))
    result={}
    for cpu in ("cortex-a53","max"):
        replies=[]
        for now,last,limit in edges:
            for prior in (0,1):
                data=struct.pack("<qqqq",now,last,limit,prior)
                reply=subprocess.run([args.qemu,"-cpu",cpu,runner],input=data,capture_output=True,timeout=15)
                want=int(bool(prior or now<last or signed(now-last)>=limit))
                require((reply.returncode,reply.stdout,reply.stderr)==(want,b"",b""),"original native signed-time case")
                replies.append(want)
        result[cpu]={"cases":len(replies),"answers_sha256":hashlib.sha256(bytes(replies)).hexdigest()}
    return {"pc":"0x4ef6c8","slice_sha256":hashlib.sha256(original).hexdigest(),"native":result}
