"""Check the measured AVX2 ChaCha20 bulk transform and its counter schedule."""
import argparse
import hashlib
import json
import subprocess
import tempfile
from pathlib import Path

from triton import Instruction, MemoryAccess
from chacha_block import HERE, Machine, OUTPUT, STATE, STACK, equal, half_round, straight, vector, words, ROUND_OPS

TABLE = (0x98fd20,0x98fe00)
FOUR = ((0x52e50,0x52eb1,0x52f22,0x52f89,0x52ffa),
        (((15,9,12,13),(14,8,10,11)), ((15,1,12,13),(14,8,9,11)),
         ((10,1,12,13),(14,8,9,11)), ((10,1,12,13),(14,8,15,11))),
        (5,6), "r10")
ONE = ((0x53180,0x531ac,0x531e1,0x53212,0x53247),
       (((10,8,9,7),),)+(((1,8,7,6),),)*3,(4,5),"rsi")
TWO = ((0x532b0,0x532dd,0x53314,0x53346,0x5337d),
       (((11,9,10,8),),)+(((1,9,8,7),),)*3,(4,5),"rsi")
THREE = ((0x533e0,0x5340d,0x53444,0x53476,0x534ad),
         (((11,9,10,8),),)+(((1,9,8,6),),)*3,(4,5),"rsi")
KERNELS=(FOUR,ONE,TWO,THREE)
ORIENTATION=((0,0,0,0),(0,0,0,0),(3,0,1,0),(3,0,1,2))


def fresh(m):
    return m.a.variable(m.cpu.newSymbolicVariable(32))


def oriented(row,shift):
    return [row[(i//4)*4+(i+shift)%4] for i in range(8)]


def rounds(raw,kernel):
    cuts,layouts,masks,counter=kernel
    m=Machine(raw)
    for r,off in zip(masks,(0x98fd40,0x98fd60)):
        m.cpu.setConcreteRegisterValue(getattr(m.r,f"ymm{r}"),int.from_bytes(raw[off:off+32],"little"))
    changed=set()
    for phase in range(4):
        current=layouts[phase]
        nxt=(phase+1)%4
        expected=[]
        for layout in current:
            rows=[[fresh(m) for _ in range(8)] for _ in range(4)]
            for r,row,shift in zip(layout,rows,ORIENTATION[phase]):
                vector(m,f"ymm{r}",oriented(row,shift))
            for lane in range(2):
                state=[word for row in rows for word in row[lane*4:lane*4+4]]
                for i in range(4):
                    half_round(m,state,[4*j+(i+j*(phase//2))%4 for j in range(4)],phase%2==0)
                for i,v in enumerate(state):
                    rows[i//4][lane*4+i%4]=v
            expected.append(rows)
        # Only the specified rows and the measured shuffle masks are live in.
        live=set(masks).union(*current)
        for r in set(range(16))-live:
            vector(m,f"ymm{r}",[fresh(m) for _ in range(8)])
        pc=cuts[phase]
        while pc<cuts[phase+1]:
            ins=Instruction(pc,raw[pc:pc+15])
            m.cpu.disassembly(ins)
            args=ins.getOperands()
            if (ins.getDisassembly().split()[0] not in ROUND_OPS or
                    not args[0].getName().startswith("ymm") or int(args[0].getName()[3:]) in masks):
                raise ValueError("unexpected round effect")
            changed.add(int(args[0].getName()[3:]))
            straight(m,pc,pc+ins.getSize())
            pc+=ins.getSize()
        for layout,rows in zip(layouts[nxt],expected):
            for r,row,shift in zip(layout,rows,ORIENTATION[nxt]):
                equal(m,words(m,f"ymm{r}"),oriented(row,shift),"bulk half round")
    for i in range(10,0,-1):
        m.setreg(counter,i)
        straight(m,cuts[-1],cuts[-1]+3)
        jump=Instruction(cuts[-1]+3,raw[cuts[-1]+3:cuts[-1]+18])
        m.cpu.disassembly(jump)
        if m.step(jump.getAddress())!=(cuts[0] if i>1 else jump.getAddress()+jump.getSize()) or m.get(counter)!=i-1:
            raise ValueError("wrong round count transition")
    return changed


def setup(raw):
    m=Machine(raw)
    m.cpu.setConcreteMemoryAreaValue(TABLE[0],raw[slice(*TABLE)])
    m.cpu.setConcreteMemoryAreaValue(0xb5320,raw[0xb5320:0xb5330])
    for i in range(16):
        vector(m,f"ymm{i}",[fresh(m) for _ in range(8)])
    return m


def execute(m,pc,stop,reads,writes):
    count=0
    while pc!=stop:
        if not 0x52da0<=pc<0x5354f or count>256:
            raise ValueError("unexpected bulk control flow")
        ins=Instruction(pc,m.raw[pc:pc+15])
        m.cpu.disassembly(ins)
        op=ins.getDisassembly().split()[0]
        args=ins.getOperands()
        nxt=pc+ins.getSize()
        if op=="vperm2i128":
            x,y=[words(m,r.getName()) for r in args[1:3]]
            halves=(x[:4],x[4:],y[:4],y[4:])
            out=[]
            for mask in (args[3].getValue()&15,args[3].getValue()>>4):
                out.extend([m.a.bv(0,32)]*4 if mask&8 else halves[mask&3])
            vector(m,args[0].getName(),out)
        elif op=="vbroadcasti128" and args[1].getBaseRegister()==m.r.rip:
            addr=(nxt+args[1].getDisplacement().getValue())%(1<<64)
            if addr!=0xb5320 or args[1].getIndexRegister().getName()!="unknown":
                raise ValueError("wrong group increment table")
            vector(m,args[0].getName(),[m.mem(addr+4*i,4) for i in range(4)]*2)
        elif op.startswith("j") or op=="ret":
            nxt=m.step(pc)
        else:
            straight(m,pc,nxt,reads,writes)
        pc=nxt
        count+=1
    return count


def set_reg(m,name,v):
    m.cpu.assignSymbolicExpressionToRegister(m.cpu.newSymbolicExpression(v),getattr(m.r,name))


def reg(m,name):
    return m.cpu.getRegisterAst(getattr(m.r,name))


def group_state(m,initial,index,install,full):
    # The fourth row contains two distinct counters in each vector register.
    a=m.a
    offset=a.extract(31,0,index*4)
    def row(i,delta):
        result=initial[4*i:4*i+4]*2
        if i==3:
            result[0]=result[0]+offset+delta
            result[4]=result[4]+offset+delta+1
        return result
    data={14:row(0,0),12:row(1,0),0:row(3,0)}
    if full:
        data.update({3:row(2,0),4:row(3,2)})
        for r,off in ((5,0x98fd40),(6,0x98fd60)):
            data[r]=[m.mem(off+j,4) for j in range(0,32,4)]
    for r,values in data.items():
        if install:
            vector(m,f"ymm{r}",values)
        else:
            equal(m,words(m,f"ymm{r}"),values,"bulk loop invariant")
    frame=STACK-0xc8
    spills=[(frame-0x80,row(2,0))]
    if full:
        spills.append((frame-0x60,[m.mem(0xb5320+4*(i%4),4) for i in range(8)]))
    for addr,values in spills:
        if install:
            for i,v in enumerate(values):
                m.cpu.assignSymbolicExpressionToMemory(m.cpu.newSymbolicExpression(v),MemoryAccess(addr+4*i,4))
        else:
            equal(m,[m.mem(addr+4*i,4) for i in range(8)],values,"loop spill")


def prefix(raw):
    m=setup(raw)
    a=m.a
    n=a.zx(6,a.variable(m.cpu.newSymbolicVariable(58)))
    ctx=STATE+0x1000
    m.setreg("rsp",STACK)
    m.setreg("rdi",STATE)
    m.setreg("rsi",ctx)
    for i in (0,8):
        m.cpu.symbolizeMemory(MemoryAccess(ctx+i,8))
    m.cpu.assignSymbolicExpressionToMemory(m.cpu.newSymbolicExpression(n),MemoryAccess(ctx+16,8))
    initial=[a.variable(m.cpu.symbolizeMemory(MemoryAccess(STATE+4*i,4))) for i in range(16)]
    reads=(TABLE,(ctx,ctx+24),(STATE,STATE+64),(STACK-0x148,STACK))
    writes=((STACK-0x148,STACK),)
    execute(m,0x52da0,0x52de6,reads,writes)
    q=a.bvlshr(n,a.bv(2,64))
    equal(m,[reg(m,r) for r in ("rcx","r8","rdx","rsi","rax")],
          [m.mem(ctx,8),m.mem(ctx+8,8),n,q,n&3],"bulk descriptor")
    if m.get("rsp")!=STACK-0xc8:
        raise ValueError("bad bulk frame")
    m.step(0x52de6,check=False)
    equal(m,[reg(m,"rip")],[a.ite(q==a.bv(0,64),a.bv(0x53108,64),a.bv(0x52dec,64))],"first group guard")
    group_state(m,initial,a.bv(0,64),False,False)
    execute(m,0x52dec,0x52e20,reads,writes)
    group_state(m,initial,a.bv(0,64),False,True)
    equal(m,[reg(m,r) for r in ("rcx","r8","rdx","rsi","rax")],
          [m.mem(ctx,8),m.mem(ctx+8,8),n,q,n&3],"first group descriptor")
    if m.get("rdi")!=STATE or m.get("r9")!=0:
        raise ValueError("incorrect initial group index")


def transform(raw,changed,groups,tail,in_place):
    m=setup(raw)
    saved=[getattr(m.r,r) for r in ("rbp","rbx","r12","r13","r14","r15")]
    incoming=[m.a.variable(m.cpu.symbolizeRegister(r)) for r in saved]
    ctx=STATE+0x1000
    source=OUTPUT if in_place else OUTPUT+0x10000
    blocks=4*groups+tail
    m.setreg("rsp",STACK)
    m.put(STACK,8,0x60000000)
    m.setreg("rdi",STATE)
    m.setreg("rsi",ctx)
    m.put(ctx,8,source)
    m.put(ctx+8,8,OUTPUT)
    m.put(ctx+16,8,blocks)
    initial=[m.a.variable(m.cpu.symbolizeMemory(MemoryAccess(STATE+4*i,4))) for i in range(16)]
    inputs=[m.a.variable(m.cpu.symbolizeMemory(MemoryAccess(source+4*i,4))) for i in range(16*blocks)]
    local=(STACK-0x148,STACK)
    reads=(local,TABLE,(STATE,STATE+64),(ctx,ctx+24),(source,source+64*blocks))
    writes=(local,(STATE+48,STATE+52),(OUTPUT,OUTPUT+64*blocks))
    a=m.a
    # Rebase memory at the current group. The arithmetic is symbolic in
    # the index; only the effective addresses of this group are fixed.
    index=a.zx(8,a.variable(m.cpu.newSymbolicVariable(56)))
    total=a.zx(6,a.variable(m.cpu.newSymbolicVariable(58))) if groups else index*4+tail
    q=a.bvlshr(total,a.bv(2,64))
    m.setreg("rsp",STACK-0xc8)
    for r,v in (("rcx",a.bv(source,64)-index*256),("r8",a.bv(OUTPUT,64)-index*256),
                ("r9",index),("rsi",q),("rdx",total),("rax",total&3)):
        set_reg(m,r,v)
    group_state(m,initial,index,True,bool(groups))
    pc=0x52e20 if groups else 0x53108
    first_counter=a.extract(31,0,index*4)
    expected=[]
    def core(index,first,n):
        nonlocal pc
        cuts,layouts,masks,counter=KERNELS[index]
        execute(m,pc,cuts[0],reads,writes)
        if m.get(counter)!=10:
            raise ValueError("incorrect initial round count")
        for r,off in zip(masks,(0x98fd40,0x98fd60)):
            equal(m,words(m,f"ymm{r}"),[m.a.bv(int.from_bytes(raw[off+i:off+i+4],"little"),32)
                  for i in range(0,32,4)],"round mask")
        for j,layout in enumerate(layouts[0]):
            for i,r in enumerate(layout):
                row=initial[4*i:4*i+4]*2
                if i==3:
                    row[0]=row[0]+first_counter+first+2*j
                    row[4]=row[4]+first_counter+first+2*j+1
                equal(m,words(m,f"ymm{r}"),row,"counter and state at round entry")
        # Substitute arbitrary final rows. The ten proved double rounds give
        # the matching unique values. Havoc every other modified vector too.
        for r in changed[index]:
            vector(m,f"ymm{r}",[fresh(m) for _ in range(8)])
        for j in range(n):
            for i in range(16):
                r=layouts[0][j//2][i//4]
                word=words(m,f"ymm{r}")[(j%2)*4+i%4]
                k=first+j
                value=initial[i]+(first_counter+k if i==12 else 0)+word
                expected.append(inputs[k*16+i]^value)
        m.setreg(counter,1)
        pc=cuts[-1]
    for i in range(groups):
        core(0,4*i,4)
    for i in range(tail):
        core(1+i,4*groups+i,1)
    if groups:
        execute(m,pc,0x53102,reads,writes)
        group_state(m,initial,index+1,False,True)
        equal(m,[reg(m,r) for r in ("rcx","r8","rdx","rax","r9","rsi")],
              [a.bv(source,64)-index*256,a.bv(OUTPUT,64)-index*256,total,total&3,index+1,q],
              "next group cursor")
        if m.get("rdi")!=STATE or m.get("rsp")!=STACK-0xc8:
            raise ValueError("lost state or frame pointer")
        m.step(0x53102,check=False)
        equal(m,[reg(m,"rip")],[a.ite(index+1==q,a.bv(0x53108,64),a.bv(0x52e20,64))],
              "group back edge")
    else:
        execute(m,pc,0x60000000,reads,writes)
    equal(m,[m.mem(OUTPUT+4*i,4) for i in range(len(expected))],expected,"bulk output")
    final=initial.copy()
    if not groups:
        final[12]=final[12]+first_counter+blocks
    equal(m,[m.mem(STATE+4*i,4) for i in range(16)],final,"bulk final state")
    equal(m,[m.cpu.getRegisterAst(r) for r in saved],incoming,"preserved bulk registers")
    if not groups and m.get("rsp")!=STACK+8:
        raise ValueError("incorrect bulk return")


def native(raw):
    """Compare executed bulk machine code with the verified single-block routine."""
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        start=0x52c40
        asm=['.text','.balign 64','.global block','.global bulk','block:']
        for lo,hi in ((start,0x52d9e),(0x52da0,0x5354f),(0xb5320,0xb5330),TABLE):
            name=f"section-{lo:x}.bin"
            (work/name).write_bytes(raw[lo:hi])
            asm.append(f".org block+{lo-start}")
            if lo==0x52da0:
                asm.append("bulk:")
            asm.append(f'.incbin "{name}"')
        asm.append('.section .note.GNU-stack,"",@progbits')
        (work/"bulk.S").write_text("\n".join(asm)+"\n")
        (work/"test.c").write_text("""
#include <stdint.h>
#include <string.h>
#include <stddef.h>
struct buffers { const unsigned char *in; unsigned char *out; size_t count; };
void block(uint32_t *, unsigned char *);
void bulk(uint32_t *, const struct buffers *);
int main(void) {
    if (!__builtin_cpu_supports("avx2")) return 1;
    unsigned char in[17*64+2], out[sizeof in], expected[sizeof in], stream[64];
    for (int n=0; n<=17; n++) for (int same=0; same<=1; same++) {
        uint32_t a[16], b[16];
        for (int i=0;i<16;i++) a[i]=0x9e3779b9u*(i+n+1);
        a[12]=~(uint32_t)(n/2);
        memcpy(b,a,sizeof a);
        for (size_t i=0;i<sizeof in;i++) in[i]=(unsigned char)(i*43+n);
        memcpy(out,in,sizeof in);
        memcpy(expected,in,sizeof in);
        struct buffers args={same?out+1:in+1,out+1,(size_t)n};
        bulk(a,&args);
        for (int j=0;j<n;j++) {
            block(b,stream);
            for (int i=0;i<64;i++) expected[1+j*64+i]^=stream[i];
        }
        if (memcmp(out,expected,sizeof out) || memcmp(a,b,sizeof a)) return 2;
    }
    return 0;
}
""")
        subprocess.run(["cc","test.c","bulk.S","-o","test"],cwd=work,check=True)
        subprocess.run([work/"test"],check=True)
    return 36


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    raw=parser.parse_args().service.read_bytes()
    digest=hashlib.sha256(raw).hexdigest()
    if digest!=json.loads((HERE/"image-evidence.json").read_bytes())["customer_files"]["rootfs/service"]["sha256"]:
        raise ValueError("different measured service")
    changed=[rounds(raw,k) for k in KERNELS]
    prefix(raw)
    for same in (True,False):
        transform(raw,changed,1,0,same)
        for tail in range(4):
            transform(raw,changed,0,tail,same)
    result=dict(service_sha256=digest,round_kernels=len(changed),half_round_cuts=16,
                loop_induction=True,tail_counts=list(range(4)),buffer_layouts=["in-place","disjoint"],
                native_cases=native(raw))
    rejected=[]
    for addr,old,new,checker,reason in (
            (0x52e22,10,9,lambda b:transform(b,changed,1,0,True),"incorrect initial round count"),
            (0x98fd40,3,2,lambda b:rounds(b,ONE),"bulk half round"),
            (0xb5320,4,3,lambda b:transform(b,changed,1,0,True),"bulk loop invariant")):
        altered=bytearray(raw)
        if altered[addr]!=old:
            raise ValueError("unexpected bulk mutation site")
        altered[addr]=new
        try:
            checker(bytes(altered))
        except ValueError as exc:
            if not str(exc).startswith(reason):
                raise
        else:
            raise ValueError("accepted changed bulk transform")
        rejected.append(hex(addr))
    result["rejected_mutations"]=rejected
    result["inputs_sha256"]={f:hashlib.sha256((HERE/f).read_bytes()).hexdigest() for f in
                            ("chacha_bulk.py","chacha_block.py","entropy.py")}
    print(json.dumps(result,indent=2))
