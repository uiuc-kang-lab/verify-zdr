"""Verify the four packed AVX2 products and squares as bounded integer polynomials."""
import argparse
import ctypes
import hashlib
import json
import random
import struct
import subprocess
from collections import Counter
from pathlib import Path

from capstone import Cs, CS_ARCH_X86, CS_MODE_64
from capstone.x86 import X86_OP_MEM, X86_OP_REG, X86_OP_IMM
from native_noise_flights import measured_image
from x25519_affine import PRIME
from x25519_edwards_rounds import PRODUCT, SQUARE_NEGATE

HERE=Path(__file__).resolve().parent
STACK,OUTPUT,LEFT,RIGHT=0x53000008,0x52000000,0x54000000,0x54001000
WEIGHTS=[1<<(51*(i//2)+26*(i%2)) for i in range(10)]


class Value:
    """An integer polynomial and inclusive bounds, optionally a slice of another value."""
    def __init__(self,terms,lo,hi,source=None):
        self.terms={m:c for m,c in terms.items() if c}
        self.lo,self.hi,self.source=lo,hi,source

    def __add__(self,other):
        terms=Counter(self.terms)
        terms.update(other.terms)
        return Value(terms,self.lo+other.lo,self.hi+other.hi)

    def __sub__(self,other):
        terms=Counter(self.terms)
        terms.subtract(other.terms)
        return Value(terms,self.lo-other.hi,self.hi-other.lo)

    def __mul__(self,other):
        terms=Counter()
        for m,x in self.terms.items():
            for n,y in other.terms.items():
                terms[tuple(sorted(m+n))]+=x*y
        endpoints=[x*y for x in (self.lo,self.hi) for y in (other.lo,other.hi)]
        return Value(terms,min(endpoints),max(endpoints))

    def fits(self,width):
        if self.lo<0 or self.hi>=1<<width:
            raise ValueError(f"arithmetic exceeds {width} bits")
        return self


def constant(n):
    return Value({():n},n,n)


def variable(name,maximum):
    return Value({(name,):1},0,maximum)


class Arithmetic:
    def __init__(self):
        self.quotients={}

    def quotient(self,x,bits):
        if bits==0:
            return x
        lo,hi=x.lo>>bits,x.hi>>bits
        if lo==hi:
            return constant(lo)
        key=(tuple(sorted(x.terms.items())),bits)
        name=self.quotients.setdefault(key,f"q{len(self.quotients)}")
        return Value({(name,):1},lo,hi)

    def slice(self,x,start,width):
        if x.source:
            x,offset,available=x.source
            width=min(width,available-start)
            start+=offset
        if width<=0:
            return constant(0)
        if x.lo<0:
            raise ValueError("slice of unbounded signed operand")
        low=self.quotient(x,start)
        if low.hi<1<<width:
            if start==0:
                return x
            result=Value(low.terms,low.lo,low.hi)
        else:
            result=low-self.quotient(x,start+width)*constant(1<<width)
            result.lo,result.hi=0,(1<<width)-1
        result.source=(x,start,width)
        return result

    def lanes(self,values,width):
        if width*len(values)==256:
            return values
        if width==32 and len(values)==4:
            return [self.slice(v,s,32) for v in values for s in (0,32)]
        if width==64 and len(values)==8:
            return [x+y*constant(1<<32) for x,y in zip(values[::2],values[1::2])]
        raise ValueError("unexpected vector layout")


def verify(raw,square,stack=STACK):
    entry,end=(SQUARE_NEGATE,0x59a76) if square else (PRODUCT,0x5d5b7)
    sp=stack
    gpr={"rdi":OUTPUT,"rsi":LEFT,"rdx":RIGHT}
    vectors,memory={},{}
    ar=Arithmetic()
    def inputs(address,prefix,quarters):
        result=[]
        for j in range(5):
            row=[variable(f"{prefix}{j}.{i}",quarters*(1<<(26 if i%4<2 else 25))//4-1) for i in range(8)]
            result.append(row)
            memory[address+32*j]=row
        return result
    left=inputs(LEFT,"x",9 if square else 21)
    right=left if square else inputs(RIGHT,"y",13)

    dis=Cs(CS_ARCH_X86,CS_MODE_64)
    dis.detail=True
    def address(arg):
        m=arg.mem
        if m.index or m.segment:
            raise ValueError("unexpected vector addressing")
        base=ins.reg_name(m.base)
        return ({"rsp":sp,"rip":ins.address+ins.size,**gpr}[base]+m.disp)%(1<<64)

    def read(arg):
        if arg.type==X86_OP_REG:
            return vectors[ins.reg_name(arg.reg)]
        if arg.type!=X86_OP_MEM or arg.size!=32:
            raise ValueError("unexpected vector read")
        addr=address(arg)
        if ins.reg_name(arg.mem.base)=="rip":
            if not 0xb5000<=addr<=0x9abdbc-32:
                raise ValueError("constant outside read-only segment")
            return [constant(int.from_bytes(raw[i:i+4],"little")) for i in range(addr,addr+32,4)]
        return memory[addr]

    def write(arg,row):
        if arg.type==X86_OP_REG:
            if arg.size!=32:
                raise ValueError("unexpected vector register width")
            vectors[ins.reg_name(arg.reg)]=row
        else:
            addr=address(arg)
            in_stack=sp-128<=addr<=stack-32 and (addr-sp)%32==0
            in_output=OUTPUT<=addr<=OUTPUT+128 and (addr-OUTPUT)%32==0
            if arg.size!=32 or not (in_stack or in_output):
                raise ValueError("unexpected vector write")
            memory[addr]=row

    for ins in dis.disasm(raw[entry:end],entry):
        op=ins.mnemonic
        args=ins.operands
        dst=args[0] if args else None
        if op in ("sub","add"):
            if ins.reg_name(dst.reg)!="rsp" or args[1].type!=X86_OP_IMM:
                raise ValueError("unexpected frame adjustment")
            sp+=args[1].imm*(-1 if op=="sub" else 1)
            continue
        if op=="mov":
            if ins.op_str!="rax, rdi":
                raise ValueError("unexpected scalar move")
            gpr["rax"]=gpr["rdi"]
            continue
        if op=="ret":
            if sp!=stack or ins.address+ins.size!=end:
                raise ValueError("incorrect field return")
            break
        if op=="vzeroupper":
            if raw[ins.address+ins.size:end]!=b"\xc3":
                raise ValueError("live vector at upper-lane clear")
            continue
        if op in ("vmovdqa","vmovdqu","vmovaps"):
            row=read(args[1])
            if op!="vmovdqu":
                for arg in args:
                    if arg.type==X86_OP_MEM and address(arg)%32:
                        raise ValueError("unaligned vector move")
        elif op=="vpxor":
            if any(arg.reg!=dst.reg for arg in args) or dst.size!=16:
                raise ValueError("unexpected zero idiom")
            vectors[ins.reg_name(dst.reg).replace("xmm","ymm")]=[constant(0)]*8
            continue
        elif op in ("vpbroadcastq","vpbroadcastd"):
            addr=address(args[1])
            size=8 if op=="vpbroadcastq" else 4
            if args[1].size!=size or ins.reg_name(args[1].mem.base)!="rip" or not 0xb5000<=addr<=0x9abdbc-size:
                raise ValueError("invalid broadcast source")
            row=[constant(int.from_bytes(raw[addr:addr+size],"little"))]*(32//size)
        elif op in ("vpunpckldq","vpunpckhdq"):
            x,y=[ar.lanes(read(arg),32) for arg in args[1:]]
            start=2 if op=="vpunpckhdq" else 0
            row=[v for h in (0,4) for i in (start+h,start+h+1) for v in (x[i],y[i])]
        elif op in ("vpaddq","vpaddd","vpsubq"):
            width=32 if op=="vpaddd" else 64
            x,y=[ar.lanes(read(arg),width) for arg in args[1:]]
            row=[(a-b if op=="vpsubq" else a+b).fits(width) for a,b in zip(x,y)]
        elif op in ("vpmuludq","vpmuldq"):
            x,y=[ar.lanes(read(arg),32)[::2] for arg in args[1:]]
            if op=="vpmuldq":
                for v in x+y:
                    v.fits(31)
            row=[(a*b).fits(64) for a,b in zip(x,y)]
        elif op=="vpblendd":
            x,y=[ar.lanes(read(arg),64) for arg in args[1:3]]
            mask=args[3].imm
            if any((mask>>(2*i)&3) not in (0,3) for i in range(4)):
                raise ValueError("partial coefficient blend")
            row=[b if mask>>(2*i)&1 else a for i,(a,b) in enumerate(zip(x,y))]
        elif op=="vpsrlq":
            n=args[2].imm
            row=[ar.slice(v,n,64) for v in ar.lanes(read(args[1]),64)]
        elif op in ("vpand","vandps"):
            x,y=map(read,args[1:])
            if any(v.lo!=v.hi for v in y):
                x,y=y,x
            width=256//max(len(x),len(y))
            x=ar.lanes(x,width)
            row=[]
            for v,mask in zip(x,ar.lanes(y,width)):
                n=mask.lo
                if mask.hi!=n or n&(n+1):
                    raise ValueError("unexpected coefficient mask")
                row.append(ar.slice(v,0,n.bit_length()))
        elif op=="vshufps":
            x,y=[ar.lanes(read(arg),32) for arg in args[1:3]]
            mask=args[3].imm
            row=[(x if i%4<2 else y)[(i//4)*4+(mask>>(2*(i%4))&3)] for i in range(8)]
        else:
            raise ValueError(f"unsupported instruction at {ins.address:#x}: {op}")
        write(dst,row)
    else:
        raise ValueError("missing field return")

    maxima=[]
    for lane,low in enumerate((0,1,4,5)):
        original=constant(0)
        for i in range(10):
            for j in range(10):
                x=left[i//2][low+2*(i%2)]
                y=right[j//2][low+2*(j%2)]
                original=original+x*y*constant(WEIGHTS[i]*WEIGHTS[j])
        result=constant(0)
        maxima.append([])
        for i in range(10):
            v=ar.lanes(memory[OUTPUT+32*(i//2)],32)[low+2*(i%2)]
            radix=1<<(26-i%2)
            if v.lo<0 or v.hi>65*radix//64:
                raise ValueError(f"field output bound at limb {i}: {v.hi}")
            maxima[-1].append(v.hi)
            result=result+v*constant(WEIGHTS[i])
        if any(lo+(hi<<26)>=1<<53 for lo,hi in zip(maxima[-1][::2],maxima[-1][1::2])):
            raise ValueError("unpacked coordinate exceeds public conversion bound")
        difference=result+original if square and lane==3 else result-original
        if any(c%PRIME for c in difference.terms.values()):
            raise ValueError(f"field identity at lane {lane}")
    return dict(quotient_symbols=len(ar.quotients),maximum_output_limbs=maxima)


def native(raw,relocs):
    storage=ctypes.create_string_buffer(3*160+31)
    out=(ctypes.addressof(storage)+31)&~31
    x,y=out+160,out+320
    ptr=ctypes.c_void_p
    generator=random.Random(25519)
    count=0
    def decode(limbs,lane):
        return sum(WEIGHTS[i]*limbs[8*(i//2)+lane+2*(i%2)] for i in range(10))%PRIME
    with measured_image(raw,relocs,()) as base:
        mul=ctypes.CFUNCTYPE(None,ptr,ptr,ptr)(base+PRODUCT)
        sq=ctypes.CFUNCTYPE(None,ptr,ptr)(base+SQUARE_NEGATE)
        for square in (False,True):
            def limit(i,quarters):
                return quarters*(1<<(26 if i%4<2 else 25))//4-1
            for trial in range(132):
                left,right=[],[]
                for i in range(40):
                    limb=(i//8)*2+(i%4)//2
                    lane=(i%8)//4*2+i%2
                    a,b=limit(i,9 if square else 21),limit(i,13)
                    if trial==0:
                        a=b=0
                    elif 2<=trial<102:
                        # Distinct lane offsets also detect cross-coordinate mixes.
                        a=a if limb==(trial//10+lane)%10 else 0
                        b=b if limb==(trial+lane)%10 else 0
                    elif trial>=102:
                        a,b=generator.randrange(a+1),generator.randrange(b+1)
                    left.append(a)
                    right.append(b)
                ctypes.memmove(x,struct.pack("<40I",*left),160)
                ctypes.memmove(y,struct.pack("<40I",*right),160)
                if square:
                    sq(out,x)
                else:
                    mul(out,x,y)
                actual=struct.unpack("<40I",ctypes.string_at(out,160))
                for lane in (0,1,4,5):
                    expected=decode(left,lane)*decode(left if square else right,lane)
                    if square and lane==5:
                        expected=-expected
                    if decode(actual,lane)!=expected%PRIME:
                        raise ValueError("native packed field residue")
                if any(v>65*(1<<(26 if i%4<2 else 25))//64 for i,v in enumerate(actual)):
                    raise ValueError("native packed field bound")
                count+=1
    return count


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    service=parser.parse_args().service
    raw=service.read_bytes()
    parent=HERE/"x25519-edwards-rounds-evidence.json"
    digest=hashlib.sha256(raw).hexdigest()
    if digest!=json.loads(parent.read_bytes())["service_sha256"]:
        raise ValueError("different measured service")
    result=[verify(raw,square) for square in (False,True)]
    if result!=[verify(raw,square,STACK+16) for square in (False,True)]:
        raise ValueError("field result depends on stack alignment")
    cases=native(raw,subprocess.check_output(["readelf","-rW",service],text=True))
    rejected=[]
    for addr,square in ((0xbaa70,False),(0x5d523,False),(0x598c9,True)):
        changed=bytearray(raw)
        changed[addr]^=0xc0 if addr==0x598c9 else 1
        try:
            verify(bytes(changed),square)
        except ValueError as exc:
            if not str(exc).startswith("field identity at lane"):
                raise
        else:
            raise ValueError("accepted altered packed field operation")
        rejected.append(hex(addr))
    sources=("x25519_vector_field.py",parent.name,"x25519_edwards_rounds.py","x25519_affine.py",
             "native_noise_flights.py")
    print(json.dumps(dict(service_sha256=digest,product=result[0],square_negate=result[1],
                          native_cases=cases,rejected_mutations=rejected,inputs_sha256={
                              s:hashlib.sha256((HERE/s).read_bytes()).hexdigest() for s in sources}),indent=2))
