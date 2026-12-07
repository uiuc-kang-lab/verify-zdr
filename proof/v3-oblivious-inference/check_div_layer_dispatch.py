"""Bind the rebuilt layer driver to its BF16 tensors and decoder frame."""
import argparse
from pathlib import Path

from check_activation import residual
from check_cache import instructions
from check_div_cache import check as cache
from check_div_entry_heads import check as heads
from check_div_logits import projection, canonicalize
from check_layer_value import check_values
from check_weight_slices import DECODER, LOGITS, SIZE, STACK, WEIGHTS, dispatch, load_word, store_word
from check_wipe import block
from compare_stack_wipe import relocations, symbols


def layers(path,on_layer):
    code=instructions(path,"7decoderNtB4_7Decoder4step","T")
    names=symbols(path)
    slot=code[0x484e7][0]+0x581753
    if not names[relocations(path)[slot]].endswith("17decoder_attention3run"):
        raise ValueError("different attention target")
    block(code,0x484a8,"""mov %r12,0x38(%rsp)
lea 0x38(%rsp),%rax
sub $0x8,%rsp
mov $0x800,%r8d
lea 0x18(%r14),%rdi
mov %r13,%rsi
mov 0x90(%rsp),%rdx
mov %rbx,%rcx
lea 0xf068(%r14),%r9
push $0x800
lea 0x6068(%r14),%rbx
push %rbx
push $0x800
call *0x581753(%rip)
add $0x20,%rsp
cmp $0xff,%al
jne 48967""")
    block(code,0x48518,"xor %eax,%eax\nnopw 0x0(%rax,%rax,1)")
    if residual(code,0x48520)!=0x48598:
        raise ValueError("different first residual exit")
    projection(code,names)
    regs=dict(rsp=STACK,r14=DECODER,rax=0,rbp=5<<36,r15=DECODER+0x1068,rbx=STACK+0xb8)
    mem={}
    for addr,v in ((DECODER,2),(DECODER+8,WEIGHTS),(DECODER+16,SIZE),(STACK+0x78,LOGITS)):
        store_word(mem,addr,v)
    def run(start,stop):
        dispatch(code,start,stop,regs,mem,events,norm_pc=0x48ce0,matrix_pc=0x49a80,
                 frame_size=0x20b8,protected=(0x8,0x18,0x58,0x78,0x88,0x98,0xa8,0xb0))
    def descriptor(offset):
        return tuple(load_word(mem,STACK+offset+i) for i in (0,8,16))

    for layer in range(28):
        events=[]
        run(0x47210,0x476d8)
        base=WEIGHTS+2*(155582464+15730944*layer)
        if (descriptor(0x38),load_word(mem,STACK+0x30),load_word(mem,STACK+0x50))!=(
                (2,base+0xc00800,256),base,2):
            raise ValueError("different head scale descriptor")
        if (load_word(mem,STACK+0x90),regs["rbp"],regs["r14"],regs["rsp"])!=(layer,5<<36,DECODER,STACK):
            raise ValueError("different layer, rotary row or frame")
        query,key,value=(DECODER+x for x in (0x2068,0x4068,0x5068))
        events.append(("heads",query,key,base-WEIGHTS+0xc00800,base-WEIGHTS+0xc00900))
        events.extend([("append",layer,key,value),("attention",layer,query,DECODER+0x6068)])
        # The checked head, cache and call sequences consume the earlier
        # descriptors. Keep only their proved live-outs and unmodified slots.
        for a in list(mem):
            if STACK+0xb8<=a<STACK+0x20b8 or STACK+0x38<=a<STACK+0x50 or STACK+0x80<=a<STACK+0x88:
                del mem[a]
        regs=dict(rsp=STACK,r14=DECODER,rbp=5<<36,rbx=DECODER+0x6068,r12=STACK+0xb8,r15=DECODER+0x1068)
        run(0x484f9,0x48518)
        events.append(("add",DECODER+0x68,DECODER+0x8068))
        run(0x48598,0x48771)
        events.append(("silu",DECODER+0x9068,DECODER+0xc068))
        for reg in ("r12","r15","rbx","r13","rax","rsi","rdi","rcx","rdx","r8","r9","r10","r11"):
            regs.pop(reg,None)
        run(0x487d4,0x4886d)
        events.append(("add",DECODER+0x68,DECODER+0x8068))
        run(0x488e8,0x47210 if layer<27 else 0x488fd)
        if regs["rax"]!=layer+1:
            raise ValueError("different next layer")
        if layer==27:
            run(0x488fd,0x48aed)
            if regs["r14"]!=LOGITS:
                raise ValueError("different output pointer")
        shapes = [(e[0],e[3],e[4]) for e in events if e[0] in ("norm","matrix")]
        expected = [("norm",1024,1024),("matrix",1024,2048),("matrix",1024,1024),
                    ("matrix",1024,1024),("matrix",2048,1024),("norm",1024,1024),
                    ("matrix",1024,3072),("matrix",1024,3072),("matrix",3072,1024)]
        if layer == 27:
            expected.extend([("norm",1024,1024),("matrix",1024,151936)])
        if shapes != expected:
            raise ValueError("different normalization or matrix dimensions")
        on_layer(layer,events)


def check(old,path,z3):
    heads(old,path,z3)
    cache(path,z3)
    check_values(path,layers)
    canonicalize(instructions(path,"7decoderNtB4_7Decoder4step","T"),z3)
    print("28 layer dispatches match the source recurrence with attention as a helper contract")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("previous",type=Path)
    cli.add_argument("service",type=Path)
    cli.add_argument("z3",type=Path)
    args=cli.parse_args()
    check(args.previous,args.service,args.z3)
