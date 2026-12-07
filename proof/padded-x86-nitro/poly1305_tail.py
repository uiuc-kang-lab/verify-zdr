"""Check the measured Poly1305 finalizer's one- and two-block tail kernels."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path

from triton import EXCEPTION, Instruction, MemoryAccess
from chacha_block import HERE, OUTPUT, STATE, STACK, equal, vector, words
import poly1305_blocks as blocks
from poly1305_init import B, P, reduce, reduction_bounds
from poly1305_powers import vector_step

# Start, coefficient cut, result, first four sums, pieces of coefficient four
KERNELS = {
    "full": (0x56366,0x5645b,0x564f7,4,(0,2,3)),
    "partial": (0x56554,0x56649,0x566e5,3,(0,2,4)),
    "pair": (0x56055,0x5622a,0x562c6,5,(4,1,2)),
}
TABLE=(0x98fd20,0x990080)


def machine(raw):
    m=blocks.setup(raw)
    m.cpu.setConcreteMemoryAreaValue(TABLE[0],raw[slice(*TABLE)])
    m.setreg("rsi",STATE)
    m.setreg("rbx",OUTPUT)
    return m


def symbol(m,width,label=None):
    var=m.cpu.newSymbolicVariable(width)
    node=m.a.variable(var)
    if label is not None:
        m.cpu.setConcreteVariableValue(var,label)
    return node


def span(m,start,stop,multiply=None,add=None):
    pc=start
    steps=0
    a=m.a
    while pc<stop:
        ins=Instruction(pc,m.raw[pc:pc+15])
        m.cpu.disassembly(ins)
        op=ins.getDisassembly().split()[0]
        args=ins.getOperands()
        nxt=pc+ins.getSize()
        def data(arg):
            if hasattr(arg,"getName"):
                return m.cpu.getRegisterAst(arg)
            base=arg.getBaseRegister()
            if base not in (m.r.rip,m.r.rsi) or arg.getIndexRegister().getName()!="unknown":
                raise ValueError("unexpected tail operand")
            addr=((nxt if base==m.r.rip else m.get("rsi"))+arg.getDisplacement().getValue())%(1<<64)
            if not any(lo<=addr<=hi-arg.getSize() for lo,hi in (TABLE,(0xbaa60,0xbaa68),(STATE,STATE+0x240))):
                raise ValueError("tail operand outside table or state")
            return m.mem(addr,arg.getSize())
        if not op.startswith("v") or not hasattr(args[0],"getName"):
            raise ValueError("unexpected kernel side effect")
        if op in ("vpblendd","vpshufd","vpbroadcastd","vpbroadcastq"):
            src=data(args[1])
            n=args[0].getSize()//4
            lanes=[a.extract(32*i+31,32*i,src) for i in range(src.getBitvectorSize()//32)]
            if op=="vpblendd":
                rhs=data(args[2])
                out=[a.extract(32*i+31,32*i,rhs) if args[3].getValue()&(1<<i) else lanes[i] for i in range(n)]
            elif op=="vpshufd":
                imm=args[2].getValue()
                out=[lanes[(i//4)*4+((imm>>(2*(i%4)))&3)] for i in range(n)]
            else:
                count=1 if op=="vpbroadcastd" else 2
                out=lanes[:count]*(n//count)
            vector(m,args[0].getName().replace("xmm","ymm"),out+[a.bv(0,32)]*(8-n))
        elif op in ("vpmuludq","vpaddq") and multiply is not None:
            lhs,rhs=[data(arg) for arg in args[1:]]
            result=[]
            for i in range(4):
                bit=64*i
                if op=="vpmuludq":
                    term=multiply(a.extract(bit+31,bit,lhs),a.extract(bit+31,bit,rhs))
                else:
                    term=add(a.extract(bit+63,bit,lhs),a.extract(bit+63,bit,rhs))
                result.extend([a.extract(31,0,term),a.extract(63,32,term)])
            vector(m,args[0].getName(),result)
        elif vector_step(m,op,args,nxt):
            pass
        elif op in ("vmovdqa","vpand","vpxor"):
            m.setreg("rip",pc)
            if m.cpu.processing(ins)!=EXCEPTION.NO_FAULT or m.get("rip")!=nxt or ins.getStoreAccess():
                raise ValueError(f"unexpected instruction {ins}")
            for cell,_ in ins.getLoadAccess():
                addr=m.fixed(cell.getLeaAst())
                if not any(lo<=addr<=hi-cell.getSize() for lo,hi in (TABLE,(STATE,STATE+0x240))):
                    raise ValueError("unexpected kernel load")
        else:
            blocks.run(m,pc,nxt)
        pc=nxt
        steps+=1
    if pc!=stop:
        raise ValueError("wrong tail cut point")
    return steps


def product(raw,name):
    start,cut,_,reg,top=KERNELS[name]
    m=machine(raw)
    a=m.a
    factors={}
    inputs={}
    pair=name=="pair"
    for k in range(2 if pair else 1):
        digits=[symbol(m,32,101+10*k+j) for j in range(5)]
        for j,d in enumerate(digits):
            for w in (1,5):
                v=d*w
                factors[v.evaluate()]=(k,j,w,v)
        packed=digits+[5*x for x in digits[2:]]+[5*digits[1]]*8
        for i,x in enumerate(packed):
            cell=MemoryAccess(STATE+0x160+64*k+4*i,4)
            m.cpu.assignSymbolicExpressionToMemory(m.cpu.newSymbolicExpression(x),cell)
    for k in range(2 if pair else 1):
        # The pair kernel masks off the top six bits of each second-block word.
        # All bits outside its five digits may contain arbitrary values.
        data=[symbol(m,32,10*k+j+1) for j in range(8)]
        for j in range(5):
            v=data[j] if k==0 else data[j]&(B-1)
            inputs[v.evaluate()]=(k,j,v)
        vector(m,("ymm4","ymm6")[k] if pair else "ymm1",data)
    tokens={}
    def token(terms):
        n=10000+len(tokens)
        v=symbol(m,64,n)
        tokens[n]=v,terms
        return v
    def expand(x):
        v,c=tokens[x.evaluate()]
        equal(m,[x],[v],"tail sum operand")
        return c
    def mul(x,y):
        if x.evaluate() in factors:
            x,y=y,x
        if x.evaluate() not in inputs or y.evaluate() not in factors:
            # Some SIMD lanes compute unused products. An opaque term survives
            # into the expected-coefficient comparison if it is ever consumed.
            return token(Counter({("unused",len(tokens)):1}))
        h,i,v=inputs[x.evaluate()]
        r,j,w,u=factors[y.evaluate()]
        equal(m,[x,y],[v,u],"tail product operands")
        return token(Counter({(h,i,r,j):w}))
    count=span(m,start,cut,mul,lambda x,y:token(expand(x)+expand(y)))
    if pair:
        equal(m,words(m,"ymm0"),[a.bv(B-1,32),a.bv(0,32)]*4,"pair reduction mask")
    def lane(r,i):
        src=m.cpu.getRegisterAst(getattr(m.r,f"ymm{r}"))
        return a.extract(64*i+63,64*i,src)
    for k in range(5):
        actual=expand(lane(reg,k)) if k<4 else sum((expand(lane(r,0)) for r in top),Counter())
        expected=Counter()
        for h in range(2 if pair else 1):
            for i in range(5):
                j=(k-i)%5
                expected[h,i,1-h if pair else 0,j]=1 if i+j<5 else 5
        if actual!=expected:
            raise ValueError(f"incorrect {name} coefficient {k}")
    return count


def carries(raw,name):
    _,cut,end,reg,top=KERNELS[name]
    m=machine(raw)
    a=m.a
    def set_qwords(r,values):
        out=[]
        for v in values:
            out.extend([a.extract(31,0,v),a.extract(63,32,v)])
        vector(m,f"ymm{r}",out)
    coeff=[a.zx(4,symbol(m,60)) for _ in range(4)]
    set_qwords(reg,coeff)
    wide=[a.zx(64,x) for x in coeff]
    final=a.bv(0,128)
    for r in top:
        v=a.zx(7,symbol(m,57))
        final+=a.zx(64,v)
        set_qwords(r,[v]+[symbol(m,64) for _ in range(3)])
    if name=="pair":
        # The pair kernel keeps the low-limb mask live from its product prefix.
        vector(m,"ymm0",[a.bv(B-1,32),a.bv(0,32)]*4)
    count=span(m,cut,end)
    expected=reduce(wide+[final],lambda x:(x&(B-1),a.bvlshr(x,a.bv(26,128))))
    equal(m,[a.zx(96,x) for x in words(m,"ymm0")[:5]],expected,"tail reduction")
    return count


def bounds():
    cap=reduce([(1<<60)-1]*5,lambda x:(min(x,B-1),x//B))
    if max(cap)>=1<<27 or sum(x*B**i for i,x in enumerate(cap))>=2*P:
        raise ValueError("tail output exceeds tag bound")
    square=reduction_bounds()
    maxima=[]
    for k in range(5):
        single=pair=0
        for i in range(5):
            j=(k-i)%5
            weight=1 if i+j<5 else 5
            if (B**(i+j)-weight*B**k)%P:
                raise ValueError("incorrect tail monomial")
            # One block after a reduced accumulator, then one additional
            # stand-alone block in the fused two-block kernel.
            single+=weight*(cap[i]+B-1)*(B-1)
            pair+=weight*((cap[i]+B-1)*square[j]+(B-1)**2)
        limit=1<<(57 if k==4 else 60)
        if max(single,pair)>=limit or max(cap)+B-1>=1<<32:
            raise ValueError("tail product or input addition overflows")
        maxima.append(max(single,pair))
    return maxima,cap


def check_registers_across_collapse(m):
    # The independently checked lane collapse has no scalar or memory outputs.
    # This permits its residue contract to be reused at every buffered count.
    pc=0x55d53
    while pc<0x55f6f:
        ins=Instruction(pc,m.raw[pc:pc+15])
        m.cpu.disassembly(ins)
        if (not ins.getDisassembly().startswith("v") or
            not ins.getOperands()[0].getName().startswith(("ymm","xmm"))):
            raise ValueError("unexpected lane collapse side effect")
        pc+=ins.getSize()
    if pc!=0x55f6f:
        raise ValueError("wrong lane collapse end")


def route(raw,prior,full,partial):
    m=machine(raw)
    a=m.a
    m.put(STATE,1,int(prior))
    messages=[]
    for i in range(full+int(partial)):
        last_partial=i==full
        addr=OUTPUT+16*i
        data=m.mem(addr,16)
        messages.append(blocks.limbs(m,data,not last_partial))
        blocks.entry(m,addr,last_partial)
        slot=STATE+(0x229 if last_partial else 0x1e0+16*i)
        blocks.run(m,0x551e0,blocks.RETURN,((slot,slot+16),(STATE+0x220,STATE+0x229)))
    tag=OUTPUT+0x1000
    m.setreg("rsp",STACK)
    m.put(STACK,8,blocks.RETURN)
    m.setreg("rdi",tag)
    m.setreg("rsi",STATE)
    pc=0x55d53 if prior else 0x55fe5
    blocks.run(m,0x55cf0,pc,((STATE,STATE+1),))
    if (m.get("rax"),m.get("rcx"),m.get("rbx"),m.get("rsi"))!=(full,int(prior),tag,STATE):
        raise ValueError("incorrect tail prelude")
    def residue():
        digits=[a.zx(5,symbol(m,27)) for _ in range(5)]
        vector(m,"ymm0",digits+[symbol(m,32) for _ in range(3)])
        return digits
    accumulator=residue() if prior else [a.bv(0,32)]*5
    if prior:
        check_registers_across_collapse(m)
        pc=0x55f6f
    path=[]
    used=0
    def kernel(name):
        nonlocal accumulator,pc,used
        start,_,end,_,_=KERNELS[name]
        blocks.run(m,pc,start,((STATE+0x220,STATE+0x228),))
        pair=name=="pair"
        actual=words(m,"ymm4" if pair else "ymm1")[:5]
        equal(m,actual,[x+y for x,y in zip(accumulator,messages[used])],"tail addend")
        if pair:
            second=words(m,"ymm6")
            equal(m,[x&(B-1) for x in second[:5]],messages[used+1],"second block")
        used+=2 if pair else 1
        path.append(name)
        accumulator=residue()
        pc=end
    if full>=2:
        kernel("pair")
    if full%2:
        kernel("full")
    if partial:
        kernel("partial")
    if messages or prior:
        blocks.run(m,pc,0x566e5,((STATE+0x220,STATE+0x228),))
        equal(m,words(m,"ymm0")[:5],accumulator,"last tail residue")
        if (m.get("rsi"),m.get("rbx"))!=(STATE,tag) or used!=len(messages):
            raise ValueError("wrong final tag destination or tail count")
    else:
        # The established empty-message theorem covers the separate pad return.
        blocks.run(m,pc,0x56923)
    return path


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    raw=parser.parse_args().service.read_bytes()
    digest=hashlib.sha256(raw).hexdigest()
    if digest!=json.loads((HERE/"image-evidence.json").read_bytes())["customer_files"]["rootfs/service"]["sha256"]:
        raise ValueError("different measured service")
    maxima,caps=bounds()
    result=dict(service_sha256=digest,coefficient_maxima=maxima,limb_maxima=caps,
                kernels={name:[product(raw,name),carries(raw,name)] for name in KERNELS},
                routes={f"{int(prior)}:{n}:{int(partial)}":route(raw,prior,n,partial)
                        for prior in (False,True) for n in range(4) for partial in (False,True)})
    # Encoding a partial block appends one byte of value 1, then zeros.
    # Check all fifteen lengths against the integer used in the recurrence.
    m=machine(raw)
    for n in range(1,16):
        payload=symbol(m,8*n)
        padded=m.a.zx(128-8*n,payload)+(1<<(8*n))
        digits=blocks.limbs(m,padded,False)
        integer=sum((m.a.zx(98,d)<<(26*i) for i,d in enumerate(digits)),m.a.bv(0,130))
        equal(m,[integer],[m.a.zx(130-8*n,payload)+(1<<(8*n))],"partial block encoding")
    result["partial_lengths"]=list(range(1,16))
    rejected=[]
    for address,old,new,run,error in (
        (0x56086,0xff,0xaa,lambda r:product(r,"pair"),"incorrect pair coefficient"),
        (0x56279,2,1,lambda r:carries(r,"pair"),"tail reduction"),
        (0x56553,0xc9,0xc8,lambda r:route(r,True,1,True),"tail addend"),
    ):
        changed=bytearray(raw)
        if changed[address]!=old:
            raise ValueError("unexpected tail mutation site")
        changed[address]=new
        try:
            run(bytes(changed))
        except ValueError as exc:
            if not str(exc).startswith(error):
                raise
        else:
            raise ValueError("accepted changed tail arithmetic")
        rejected.append(hex(address))
    result["rejected_mutations"]=rejected
    result["inputs_sha256"]={name:hashlib.sha256((HERE/name).read_bytes()).hexdigest() for name in
        ("poly1305_tail.py","poly1305_blocks.py","poly1305_init.py","poly1305_powers.py",
         "poly1305_tag.py","chacha_block.py","entropy.py")}
    print(json.dumps(result,indent=2))
