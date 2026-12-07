"""Check how the AVX2 finalizer combines four lane accumulators."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path

from triton import Instruction, MemoryAccess
from chacha_block import HERE, OUTPUT, STACK, STATE, equal, words, vector
import poly1305_blocks as blocks
from poly1305_powers import vector_step
from poly1305_init import B, P, reduce, reduction_bounds


def check(raw):
    m=blocks.setup(raw)
    a=m.a

    def symbol(n,width):
        var=m.cpu.newSymbolicVariable(width)
        node=a.variable(var)
        m.cpu.setConcreteVariableValue(var,n)
        return node

    def store(off,data):
        for i,word in enumerate(data):
            cell=MemoryAccess(STATE+off+4*i,4)
            m.cpu.assignSymbolicExpressionToMemory(m.cpu.newSymbolicExpression(word),cell)

    # The powers checker establishes these packed state slots. Labels only
    # identify candidate factors; the solver checks the full symbolic operand.
    keys=[[symbol(1000+20*k+j,32) for j in range(5)] for k in range(4)]
    first,second,third,fourth=keys
    store(0x20,first+[x*5 for x in first[2:]]+[first[1]*5]*8)
    store(0x60,third+[second[i] for i in (1,3,4)])
    store(0x80,fourth+[second[i] for i in (0,2,4)])
    factors={}
    for k,digits in enumerate(keys):
        for j,d in enumerate(digits):
            for w in (1,5):
                node=d*w
                factors[node.evaluate()]=(k,j,w,node)
    inputs={}
    for i in range(4):
        for j,off in enumerate((0xe0,0x100,0xe4,0x104,0x120)):
            node=symbol(1+i*5+j,32)
            inputs[node.evaluate()]=(i,j,node)
            store(off+8*i,[node])

    tokens={}
    def token(terms):
        n=10001+len(tokens)
        node=symbol(n,64)
        tokens[n]=node,terms
        return node

    def expand(x):
        node,terms=tokens[x.evaluate()]
        equal(m,[x],[node],"lane sum operand")
        return terms

    def multiply(x,y):
        if x.evaluate() in factors:
            x,y=y,x
        lane,i,expected_x=inputs[x.evaluate()]
        k,j,w,expected_y=factors[y.evaluate()]
        equal(m,[x,y],[expected_x,expected_y],"lane product operands")
        return token(Counter({(lane,i,k,j):w}))

    def add(x,y):
        return token(expand(x)+expand(y))

    m.put(STATE,1,1)
    m.setreg("rsp",STACK)
    m.setreg("rdi",OUTPUT)
    m.setreg("rsi",STATE)
    m.put(STACK,8,blocks.RETURN)
    count=blocks.run(m,0x55cf0,0x55d53,((STATE,STATE+1),))
    pc=0x55d53
    while pc<0x55edb:
        ins=Instruction(pc,raw[pc:pc+15])
        m.cpu.disassembly(ins)
        op=ins.getDisassembly().split()[0]
        args=ins.getOperands()
        nxt=pc+ins.getSize()
        if vector_step(m,op,args,nxt):
            pass
        elif op=="vinserti128":
            src=words(m,args[1].getName())
            half=m.cpu.getRegisterAst(args[2])
            j=4*(args[3].getValue()&1)
            src[j:j+4]=[a.extract(i+31,i,half) for i in range(0,128,32)]
            vector(m,args[0].getName(),src)
        elif op=="vperm2i128":
            lhs,rhs=[words(m,r.getName()) for r in args[1:3]]
            halves=[lhs[:4],lhs[4:],rhs[:4],rhs[4:]]
            imm=args[3].getValue()
            out=[]
            for select in (imm&15,imm>>4):
                out.extend([a.bv(0,32)]*4 if select&8 else halves[select&3])
            vector(m,args[0].getName(),out)
        else:
            blocks.run(m,pc,nxt,multiply=multiply,add=add)
        pc=nxt
        count+=1
    if (m.get("rax"),m.get("rcx"),m.get("rsi"),m.get("rbx"))!=(0,1,STATE,OUTPUT):
        raise ValueError("incorrect tail state after lane products")
    for k in range(5):
        reg="ymm0" if k<4 else "ymm1"
        src=m.cpu.getRegisterAst(getattr(m.r,reg))
        bit=64*(k%4)
        expected=Counter()
        for lane in range(4):
            for i in range(5):
                j=(k-i)%5
                expected[lane,i,3-lane,j]=1 if i+j<5 else 5
        if expand(a.extract(bit+63,bit,src))!=expected:
            raise ValueError("incorrect lane collapse coefficient")
    return count


def reduce_to_tag(raw):
    m=blocks.setup(raw)
    a=m.a
    packed=[]
    coefficients=[]
    for i in range(8):
        width=60 if i<5 else 64
        x=a.variable(m.cpu.newSymbolicVariable(width))
        coefficients.append(a.zx(128-width,x))
        word=a.zx(64-width,x)
        packed.extend([a.extract(31,0,word),a.extract(63,32,word)])
    vector(m,"ymm0",packed[:8])
    vector(m,"ymm1",packed[8:])
    for reg,value in (("rax",0),("rcx",1),("rsi",STATE),("rbx",OUTPUT)):
        m.setreg(reg,value)
    pc=0x55edb
    count=0
    while pc<0x55f6f:
        ins=Instruction(pc,raw[pc:pc+15])
        m.cpu.disassembly(ins)
        op=ins.getDisassembly().split()[0]
        nxt=pc+ins.getSize()
        if not vector_step(m,op,ins.getOperands(),nxt):
            blocks.run(m,pc,nxt)
        pc=nxt
        count+=1
    expected=reduce(coefficients[:5],lambda x: (x&(B-1),a.bvlshr(x,a.bv(26,128))))
    equal(m,[a.zx(96,x) for x in words(m,"ymm0")[:5]],expected,"collapsed limb")
    # With no buffered or partial tail, the path feeds these same digits
    # directly to the measured tag writer. Keep the other lanes arbitrary.
    digits=[a.variable(m.cpu.newSymbolicVariable(32)) for _ in range(8)]
    vector(m,"ymm0",digits)
    count+=blocks.run(m,pc,0x566e5)
    equal(m,words(m,"ymm0"),digits,"tag writer input")
    if m.get("rsi")!=STATE or m.get("rbx")!=OUTPUT:
        raise ValueError("incorrect key or tag destination")
    return count


def group_identity():
    # Keys are (input variable, exponent of r). Equality of coefficients
    # proves the induction step for any r in the field and any group count.
    def scale(poly, power):
        return Counter({(v,k+power):c for (v,k),c in poly.items()})
    def combine(lanes):
        out=Counter()
        for lane,power in zip(lanes,(4,3,2,1)):
            out.update(scale(lane,power))
        return out
    old=[Counter({(i,0):1}) for i in range(4)]
    message=[Counter({(i+4,0):1}) for i in range(4)]
    def serial(h):
        for block in message:
            h=scale(h+block,1)
        return h
    if combine(message)!=serial(Counter()):
        raise ValueError("first four-block polynomial")
    if combine([scale(h,4)+b for h,b in zip(old,message)])!=serial(combine(old)):
        raise ValueError("repeated four-block polynomial")
    return True


def bounds():
    lane_caps=blocks.carry_identity()
    key_caps=reduction_bounds()
    maxima=[]
    for k in range(5):
        total=0
        for i,cap in enumerate(lane_caps):
            j=(k-i)%5
            w=1 if i+j<5 else 5
            if (B**(i+j)-w*B**k)%P:
                raise ValueError("incorrect field fold")
            total+=cap*w*(3*key_caps[j]+B-1)
        if total>=1<<60:
            raise ValueError("lane coefficient exceeds 60 bits")
        maxima.append(total)
    output=reduce([(1<<60)-1]*5,lambda x:(min(x,B-1),x//B))
    if max(output)>=1<<27 or sum(x*B**i for i,x in enumerate(output))>=2*P:
        raise ValueError("collapsed state exceeds tag writer precondition")
    return maxima,output


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    raw=parser.parse_args().service.read_bytes()
    digest=hashlib.sha256(raw).hexdigest()
    if digest!=json.loads((HERE/"image-evidence.json").read_bytes())["customer_files"]["rootfs/service"]["sha256"]:
        raise ValueError("different measured service")
    maxima,limbs=bounds()
    result=dict(service_sha256=digest,coefficient_maxima=maxima,limb_maxima=limbs,
                group_induction=group_identity(), product_instructions=check(raw),carry_and_tag_handoff_instructions=reduce_to_tag(raw))
    changed=bytearray(raw)
    if changed[0x55f26]!=2:
        raise ValueError("unexpected collapse fold")
    changed[0x55f26]=1
    try:
        reduce_to_tag(bytes(changed))
    except ValueError as exc:
        if not str(exc).startswith("collapsed limb"):
            raise
    else:
        raise ValueError("accepted changed collapse fold")
    result["rejected_mutation"]="0x55f26"
    result["inputs_sha256"]={name:hashlib.sha256((HERE/name).read_bytes()).hexdigest() for name in
        ("poly1305_collapse.py","poly1305_powers.py","poly1305_blocks.py","poly1305_init.py",
         "poly1305_tag.py","chacha_block.py","entropy.py")}
    print(json.dumps(result,indent=2))
