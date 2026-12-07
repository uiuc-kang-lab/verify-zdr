"""Execute the pinned fixed-window routine with abstract limbs for an arbitrary base."""
from copy import copy
from dataclasses import dataclass
from pathlib import Path
import hashlib
import json
import re
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'client-p384-import'))
from machine import Machine, Terms, disassemble, signed

EXP='bn_mod_exp_mont_fixed_top'
GATHER='MOD_EXP_CTIME_COPY_FROM_PREBUF'
TO='bn_to_mont_fixed_top'
MUL='bn_mul_mont_fixed_top'
FROM='bn_from_mont_fixed_top'
CORE='bn_mul_mont'
NATIVE=(EXP,GATHER,MUL,'bn_get_bits','bn_wexpand','BN_is_odd')
LEAVES=(TO,CORE,FROM,'BN_CTX_start','BN_CTX_end','BN_ucmp','memset','OPENSSL_cleanse','CRYPTO_free')
RADIX=1<<384
MASK=(1<<64)-1
STACK=0x400000
OUT,BASE,POWER,MOD,CTX,MONT=[0x10000000+i*0x1000 for i in range(6)]
ROM=0x22dd50


def need(ok,why):
    if not ok:raise ValueError(why)


@dataclass(frozen=True)
class Limb:
    exponent:int
    index:int


@dataclass(frozen=True)
class Unknown:
    name:str


class Concrete(Terms):
    def op(self,op,a,b):
        if op=='bvor' and not isinstance(a,Unknown) and not isinstance(b,Unknown):
            if a==0:return b
            if b==0 or a==b:return a
        need(isinstance(a,int) and isinstance(b,int),'arithmetic on opaque limb or volatile register')
        return super().op(op,a,b)

    def test(self,op,a,b,width):
        need(isinstance(a,int) and isinstance(b,int),'branch on opaque input')
        return super().test(op,a,b,width)


class Runner(Machine):
    def __init__(self,ops,src,n,rom,align):
        self.ops,self.targets,self.src=ops,{start:k for k,(start,_) in src.items()},src
        self.s=Concrete()
        self.r={f'x{i}':Unknown(f'initial_{i}') for i in range(31)}
        self.r.update({'sp':STACK+align,**{f'x{i}':v for i,v in enumerate((OUT,BASE,POWER,MOD,CTX,MONT))}})
        self.raw={};self.tokens={};self.n=n
        for addr,v,width in [(ROM,int.from_bytes(rom,'little'),8),(MOD,MOD+128,8),(MOD+8,6,4),
                             (MONT+24,MONT+256,8),(MONT+32,6,4),
                             (MONT+72,(-pow(n,-1,1<<64))&MASK,8),(POWER,POWER+128,8),(POWER+8,6,4),(BASE+16,0,4)]:
            self.write_int(addr,v,width)
        for i in range(6):
            self.write_int(MOD+128+i*8,n>>(64*i)&MASK,8)
            self.write_int(MONT+256+i*8,n>>(64*i)&MASK,8)
            self.write_int(POWER+128+i*8,(n-2)>>(64*i)&MASK,8)
        self.initial_sp=STACK+align;self.scope=0;self.flags=None;self.visited=set()
        self.gathers=[];self.products=[];self.bit_positions=[];self.events=[];self.failure_cuts=0
        self.output=None;self.powerbuf=None;self.frame=None;self.table_checked=False
        self.gather_reads=None;self.failing=False
        self.clear=0;self.steps=0;self.four_operands=None;self.core_calls=0;self.alias_counts={}

    def get(self,r):
        if r.startswith('#'):return int(r[1:],0)&MASK
        if r in ('xzr','wzr'):return 0
        val=self.r['x'+r[1:] if r.startswith('w') else r]
        if not r.startswith('w'):return val
        need(isinstance(val,int),'32-bit operation on nonnumeric data')
        return val&0xffffffff

    def set(self,r,value):
        if r in ('xzr','wzr'):return
        if r.startswith('w'):
            need(isinstance(value,int),'32-bit write from opaque limb');value&=0xffffffff
            r='x'+r[1:]
        self.r[r]=value

    def write_int(self,addr,v,size):
        for i in range(size):self.raw[addr+i]=v>>(i*8)&255

    def memory(self,p,size,value=None):
        need(isinstance(p,int),'non-address dereference')
        if value is None:
            if self.failing:need(self.frame-120<=p<self.initial_sp,'failure read computational output')
            if self.gather_reads is not None and self.powerbuf<=p<self.powerbuf+1536:
                need(size==8 and (p-self.powerbuf)%8==0,'unaligned gather')
                self.gather_reads.append((p-self.powerbuf)//8)
            if p in self.tokens and size==8:return self.tokens[p]
            need(not any((p+i)&~7 in self.tokens for i in range(size)),'partial abstract-limb read')
            return int.from_bytes(bytes(self.raw[p+i] for i in range(size)),'little')
        need(STACK-4096<=p<=STACK+64-size,'write outside local stack')
        for addr in range(p&~7,p+size,8):
            if addr in self.tokens:
                need(p<=addr and addr+8<=p+size,'partial write to opaque word')
                self.tokens.pop(addr)
        if isinstance(value,int):self.write_int(p,value,size)
        else:
            need(size==8 and p%8==0,'misaligned abstract word')
            self.tokens[p]=value

    def addr(self,arg,post):
        ix=re.fullmatch(r'\[(\w+), (\w+), (?:uxtw|lsl) #(\d+)\]',arg)
        if ix:
            need(not post,'indexed writeback')
            return (self.get(ix[1])+(self.get(ix[2])<<int(ix[3])))&MASK
        return super().addr(arg,post)

    def cond(self,cc):
        if cc=='ge':return not super().cond('lt')
        if cc=='le':return not super().cond('gt')
        if cc=='hs':return not super().cond('lo')
        return super().cond(cc)

    def branch(self,p,pc):
        need(isinstance(p,bool),'unresolved conditional')
        return p

    def step(self,pc):
        op,args=self.ops[pc]; self.steps+=1
        self.visited.add(pc)
        g,s=self.get,self.set
        width=32 if args and args[0].startswith('w') else 64
        if op=='bl':
            dst=pc+signed(g(args[0]),64);s('x30',pc+4)
            self.call_routine(pc,self.targets[dst])
        elif op in ('ldur','stur') or op=='ldr' and args[0]=='d0':
            reg=args[0];size=4 if reg.startswith('w') else 8
            addr=self.addr(args[1],[])
            if op=='stur':self.memory(addr,size,g(reg))
            else:s(reg,self.memory(addr,size))
        elif op in ('sxtw','neg','mvn'):
            v=g(args[1])
            s(args[0],(signed(v,32) if op=='sxtw' else -v if op=='neg' else ~v)&MASK)
        elif op in ('lsl','asr','lsr'):
            a,b=g(args[1]),g(args[2])%width
            need(isinstance(a,int),'shifted arbitrary data')
            s(args[0],(a<<b if op=='lsl' else signed(a,width)>>b if op=='asr' else a>>b)&MASK)
        elif op=='ubfiz':
            v=(g(args[1])&((1<<g(args[3]))-1))<<g(args[2])
            s(args[0],v&MASK)
        elif op=='cmn':
            # The only consumer is b.lt, equivalent here to a signed compare
            # with -63. Both 32-bit arguments are small counter values.
            need(args[1]=='#63' and self.ops[pc+4][0] in ('mvn','b.lt'),'unknown CMN use')
            self.flags=(g(args[0]),-63&0xffffffff,32)
        elif op=='sdiv':
            a,b=signed(g(args[1]),width),signed(g(args[2]),width)
            need(a>=0 and b>0,'unexpected signed divide domain')
            s(args[0],a//b)
        elif op=='msub':s(args[0],(g(args[3])-g(args[1])*g(args[2]))&MASK)
        elif op=='cmp' and args[2:]==['lsl #12']:self.flags=(g(args[0]),g(args[1])<<12,width)
        elif op=='add' and args[3:]==['uxtw #3']:s(args[0],(g(args[1])+(g(args[2])<<3))&MASK)
        else:return super().step(pc)
        return pc+4

    def execute(self,name):
        pc=self.src[name][0]
        frame={r:self.get(r) for r in ('sp',*(f'x{i}' for i in range(19,31)))}
        while pc is not None:
            need(self.steps<300000,'unexpected execution length')
            pc=self.step(pc)
        need(all(self.get(r)==v for r,v in frame.items()),'stack/register return in '+name)

    def read_bn(self,obj):
        need(self.memory(obj+8,4)==6 and self.memory(obj+16,4)==0,'invalid fixed-top magnitude')
        data=self.memory(obj,8)
        need(obj in (self.frame-24,self.frame-48) and self.memory(obj+12,4)==6 and
             data==self.powerbuf+(1536 if obj==self.frame-24 else 1584),'invalid scratch capacity/address')
        words=[self.memory(data+i*8,8) for i in range(6)]
        if all(isinstance(v,int) for v in words):
            need(sum(v<<(64*i) for i,v in enumerate(words))==RADIX-self.n,'incorrect Montgomery one')
            return 0
        need(isinstance(words[0],Limb),'not a Montgomery value')
        exponent=words[0].exponent
        need(words==[Limb(exponent,i) for i in range(6)],'mixed table columns or limb order')
        return exponent

    def write_bn(self,obj,e):
        need(obj in (self.frame-24,self.frame-48) and self.memory(obj+12,4)==6,'wrong arithmetic destination')
        data=self.memory(obj,8)
        need(data==self.powerbuf+(1536 if obj==self.frame-24 else 1584),'scratch limb address')
        for i in range(6):self.memory(data+i*8,8,Limb(e,i))
        self.memory(obj+8,4,6);self.memory(obj+16,4,0)

    def table(self):
        for exponent in range(32):
            vals=[self.memory(self.powerbuf+(32*i+exponent)*8,8) for i in range(6)]
            if exponent==0:
                need(all(isinstance(v,int) for v in vals) and sum(v<<(64*i) for i,v in enumerate(vals))==RADIX-self.n,
                     'bad table identity')
            else:need(vals==[Limb(exponent,i) for i in range(6)],'table differs from powers 0..31')
        self.table_checked=True

    def call_routine(self,pc,name):
        g=self.get
        a=[g(f'x{i}') for i in range(5)]
        if self.failing:need(name in ('OPENSSL_cleanse','CRYPTO_free','BN_CTX_end'),'failure resumed arithmetic')
        if name=='bn_get_bits':
            need(a[0]==POWER,'bit extraction from wrong BIGNUM')
            self.bit_positions.append(a[1]&0xffffffff)
            self.execute(name);return
        if name==GATHER:
            need(a[1:3]==[6,self.powerbuf] and a[4]==5 and a[3]<32,'gather arguments')
            if not self.gathers:self.table()
            self.gather_reads=[];self.execute(name)
            reads=self.gather_reads;self.gather_reads=None
            need(len(reads)==192 and set(reads)==set(range(192)),'gather table footprint')
            actual=self.read_bn(a[0])
            need(actual==a[3],'lookup placed the wrong column in the destination')
            self.gathers.append(actual);self.events.append(('gather',actual))
            return
        if name in ('bn_wexpand','BN_is_odd'):
            self.execute(name);return
        if name==MUL:
            need(a[3:5]==[MONT,CTX] and self.scope==1,'wrong multiplication context')
            left,right=self.read_bn(a[1]),self.read_bn(a[2])
            self.products.append((pc,left,right));self.events.append(('mul',pc,left,right))
            desc=a[:3]
            alias=('separate-destination-square' if desc[1]==desc[2] and desc[0]!=desc[1] else
                   'destination-and-both-inputs' if desc[0]==desc[1]==desc[2] else
                   'destination-is-left' if desc[0]==desc[1] else 'destination-is-right' if desc[0]==desc[2] else 'disjoint')
            self.alias_counts[alias]=self.alias_counts.get(alias,0)+1
            self.four_operands=([self.memory(o,8) for o in desc],left,right)
            prior_calls=self.core_calls
            self.execute(name)
            need(self.get('w0')==1 and self.core_calls==prior_calls+1 and self.read_bn(desc[0])==left+right,
                 'fixed-top wrapper failed to certify one six-limb result')
            self.four_operands=None
            self.failed_return(pc+4)
            return
        result=1
        if name==CORE:
            ptrs,left,right=self.four_operands
            need(a[:3]==ptrs and a[3:5]==[MONT+256,MONT+72] and self.get('x5')==6,'native Montgomery limb arguments')
            m=sum(self.memory(a[3]+8*i,8)<<(64*i) for i in range(6))
            need(m==self.n and (self.memory(a[4],8)*m+1)&MASK==0,'Montgomery context input premise')
            # The alias-safe core reads both six-word operands before replacing
            # the destination's six words with their canonical Montgomery product.
            for i in range(6):self.memory(a[0]+8*i,8,Limb(left+right,i))
            self.core_calls+=1
        elif name=='BN_ucmp':
            need(a[:2]==[BASE,MOD],'base/order comparison');result=0xffffffff
        elif name=='BN_CTX_start':
            need(a[0]==CTX and self.scope==0,'context start');self.scope=1
        elif name=='BN_CTX_end':
            need(a[0]==CTX and self.scope==1,'context end');self.scope=0
        elif name=='memset':
            self.frame=g('x29');self.powerbuf=a[0]
            need(a[1:3]==[0,1792] and a[0]%64==0 and g('sp')<=a[0]<a[0]+1792<=self.frame-128,
                 'table allocation or alignment')
            for i in range(0,1792,8):self.memory(a[0]+i,8,0)
            result=a[0]
        elif name==TO:
            need(a[:4]==[self.frame-48,BASE,MONT,CTX] and self.scope==1,'wrong conversion of base')
            self.write_bn(a[0],1)
        elif name==FROM:
            need(a[:4]==[OUT,self.frame-24,MONT,CTX] and self.scope==1 and self.output is None,'final destination')
            self.output=self.read_bn(a[1])
        elif name=='OPENSSL_cleanse':
            need(a[:2]==[self.powerbuf,1792],'wrong cleanse interval');self.clear+=1
        elif name=='CRYPTO_free':
            need(a[0]==0,'heap scratch unexpectedly used')
        else:raise ValueError('unexpected leaf: '+name)
        for i in range(19):self.r[f'x{i}']=Unknown(f'volatile{i}')
        self.r['x30']=Unknown('leaf link');self.r['d0']=Unknown('leaf SIMD');self.flags=None
        self.set('x0',result)
        if name in (TO,FROM):self.failed_return(pc+4)

    def failed_return(self,pc):
        # At a false helper return the result's numerical contents are unspecified.
        # The failure tail must avoid reading any result/table limbs before returning.
        other=copy(self)
        other.r=self.r.copy();other.visited=set();other.failing=True
        other.set('x0',0)
        for _ in range(56):
            if pc is None:break
            pc=other.step(pc)
        need(pc is None and other.get('w0')==0 and other.scope==0 and other.clear==1,
             'failed helper reached success or skipped cleanup')
        need(other.get('sp')==self.initial_sp,'failure stack')
        self.failure_cuts+=1

    def verify(self):
        self.execute(EXP)
        need(self.get('w0')==1 and self.scope==0 and self.clear==1 and self.table_checked,'bad exp return')
        need(self.output==self.n-2,'final symbolic exponent differs from n-2')
        need(self.bit_positions==list(range(375,-1,-5)),'wrong contiguous windows')
        self.validate_chain()
        need(self.alias_counts=={'separate-destination-square':1,'destination-is-right':29,
             'destination-and-both-inputs':380,'destination-is-left':76},'operand aliases')
        need(self.core_calls==486,'core multiplication count')
        digits=[((self.n-2)>>p)&(15 if p==380 else 31) for p in [380,*self.bit_positions]]
        need(self.gathers==digits,'inconsistent extracted digits')
        from collections import Counter
        counts=Counter(hex(pc) for pc,_,_ in self.products)
        need(counts=={'0x3a4dbc':1,'0x3a4e4c':29,**{hex(pc):76 for pc in
                    [0x3a4f78,0x3a4f9c,0x3a4fb8,0x3a4fdc,0x3a5000,0x3a5070]}},'wrong multiplication count')
        return {'instructions':self.steps,'distinct_instruction_addresses':len(self.visited),
                'leading_width':4,'five_bit_windows':76,'digits':self.gathers,
                'multiplications_by_site':dict(sorted(counts.items())),'total_products':len(self.products),
                'failed_wrapper_or_conversion_returns':self.failure_cuts,'six_word_core_calls':self.core_calls,
                'operand_aliases':self.alias_counts,'nonnegative_six_limb_operand_checks':2*self.core_calls,
                'context_n0_required_hex':format(self.memory(MONT+72,8),'016x'),
                'arithmetic_events_sha256':hashlib.sha256(json.dumps(self.events,separators=(',',':')).encode()).hexdigest()}

    def validate_chain(self):
        events=iter(self.events)
        need(next(events)==('mul',0x3a4dbc,1,1),'table seed operands')
        for i in range(3,32):need(next(events)==('mul',0x3a4e4c,1,i-1),'precomputation operands')
        head,acc=next(events);need(head=='gather','leading digit')
        for _ in range(76):
            for site in (0x3a4f78,0x3a4f9c,0x3a4fb8,0x3a4fdc,0x3a5000):
                need(next(events)==('mul',site,acc,acc),'squaring used another operand')
                acc+=acc
            tag,digit=next(events);need(tag=='gather','missing digit')
            need(next(events)==('mul',0x3a5070,acc,digit),'wrong digit product')
            acc+=digit
        need(next(events,None) is None and acc==self.output,'final accumulator')
