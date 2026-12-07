"""Execute the field inversion callback and the linked flag-sensitive exponent dispatcher."""
from collections import Counter
from hashlib import sha256
import json
import re
from decode_machine import DecodeMachine,Value,constant,initialize,SP,EXIT,require,ldwords,storewords
from layout import abi,callee
from words import solve,conjunction,sym
from machine import lit
from dispatch import P
R=1<<384;B=1<<64
GROUP,OUT,BASE,POWER,MOD,CTX,MONT=(0x220000+i*0x1000 for i in range(7))
POOL=0x240000
def buf(obj):return obj+0x100
class Scan(DecodeMachine):
    def __init__(self,code,pcs,width,flags,alias,topout,order,failure=None):
        super().__init__(code);initialize(self);self.pcs=pcs;self.names={pc:k for k,pc in pcs.items()}
        self.dest=BASE if alias else OUT;self.width=width;self.flags_in=flags;self.topout=topout
        self.depth=0;self.pool=[];self.exponents={};self.events=[];self.bitchecks=[];self.norm=[];self.issue=None
        self.fail=failure;self.returned=None;self.rejections=0;self.boundary=None;self.fixed=False;self.steps=0;self.sites=Counter()
        self.writable=[(SP-1024,SP),(OUT,OUT+0x600),(BASE,BASE+0x600),(POWER,POWER+0x600),(POOL,POOL+0x18000)]
        for obj,top,flag in ((OUT,0,0),(BASE,width,flags[1]),(POWER,0,flags[0]),(MOD,6,flags[2])):
            self.descriptor(obj,top,flag)
        for i in range(width):self.store(buf(BASE)+8*i,Value(i+1,64,f'base{i}'))
        storewords(self,buf(MOD),[constant(P>>(64*i)) for i in range(6)])
        self.store(GROUP+64,constant(MOD));self.store(GROUP+120,constant(MONT))
        self.store(MONT+24,constant(buf(MOD)));self.store(MONT+32,constant(6,32));self.store(MONT+40,constant(0,32))
        self.store(MONT+72,constant((-pow(P,-1,B))%B))
        # The group field and context modulus use separate arrays. Equal
        # values are established by the attached-context parent proof.
        self.store(MONT+24,constant(MONT+0x200))
        storewords(self,MONT+0x200,[constant(P>>(64*i)) for i in range(6)])
        self.descriptor(MONT,6);storewords(self,buf(MONT),[constant((R**2%P)>>(64*i)) for i in range(6)])
        self.storage_mode=order
        self.store(POWER+12,constant(12 if order==1 else 0,32))
        if order!=1:self.store(POWER,constant(0))
        if self.dest==OUT and order!=1:self.store(OUT,constant(0));self.store(OUT+12,constant(0,32))
        self.grows={}
        for i,obj in enumerate((POWER,BASE,MOD)):
            nm=f'flags{i}';self.decls.append(sym(nm,32));self.store(obj+20,Value(flags[i],32,nm))
            self.facts.append(f'(= (bvand {nm} {lit(4,32)}) {lit(flags[i],32)})')
        for i,v in enumerate((GROUP,self.dest,BASE,CTX)):self.set(f'x{i}',v)
    def descriptor(self,obj,top,flag=0):
        self.store(obj,constant(buf(obj)));self.store(obj+8,constant(top,32));self.store(obj+12,constant(6,32))
        self.store(obj+16,constant(0,32));self.store(obj+20,constant(flag,32))
    def arg(self,items,n):
        if len(items)==2 and items[1].startswith('uxtw'):
            v=self.crop(self.operand(items[0],32),n);s=items[1].split()
            return self.shift(v,'lsl',constant(int(s[1][1:],0) if len(s)==2 else 0,n))
        return super().arg(items,n)
    def compare(self,a,b):
        super().compare(a,b)
        self.flags['mi']=self.crop(self.op('sub',a,b),1,a.size-1)
        self.flags['vs']=self.op('eor',self.flags['mi'],self.flags['lt'])
    def step(self,pc,hook):
        op,body=self.code[pc];a=body.split(', ')
        if op=='mvn' and a[0].startswith('v'):
            x=self.reg['q'+a[1].split('.')[0][1:]];self.reg['q'+a[0].split('.')[0][1:]]=self.op('eor',x,constant(-1,128));return pc+4
        if op=='ldrb':
            require(a[1].startswith('[x') and a[2]=='#0x14]','unknown byte read')
            self.put(a[0],self.crop(self.load(self.addr(self.read(a[1][1:]))+20,32),8));return pc+4
        if op in ('adds','cmn'):
            off=1 if op=='adds' else 0
            x=self.read(a[off]);y=self.arg(a[off+1:],x.size);z=self.adding(x,y,constant(0,1))
            if op=='adds':self.put(a[0],z)
            self.flags.update(eq=self.comp('eq',z,constant(0,z.size)),mi=self.crop(z,1,z.size-1));return pc+4
        return super().step(pc,hook)
    def args(self,n):return [self.addr(self.read(f'x{i}')) for i in range(n)]
    def exact(self,obj):return sum(self.addr(v)<<(64*i) for i,v in enumerate(ldwords(self,self.addr(self.load(obj,64)),self.addr(self.load(obj+8,32)))))
    def grow(self,obj,requested):
        cap=self.addr(self.load(obj+12,32));old=self.addr(self.load(obj,64))
        if requested<=cap:return
        live=self.addr(self.load(obj+8,32));require(live<=cap,'invalid old capacity')
        values=ldwords(self,old,live)
        count=self.grows.get(obj,0)+1;self.grows[obj]=count
        new=buf(obj)+(0x80*count if self.storage_mode==2 else 0)
        require(count<=4,'unexpected grow sequence')
        if new!=old:
            for i in range(cap):
                self.storage.pop(old+8*i,None);self.mem.pop(old+8*i,None);self.mem.pop(old+8*i+4,None)
            self.store(obj,constant(new));storewords(self,new,values)
        self.store(obj+12,constant(requested,32))
    def power(self,obj):
        require(self.load(obj+8,32)==constant(6,32) and self.load(obj+16,32)==constant(0,32),'unqualified multiply operand')
        vs=ldwords(self,self.addr(self.load(obj,64)),6)
        if all(v.symbol is None for v in vs):
            require(sum(v.value<<(64*i) for i,v in enumerate(vs))==R-P,'wrong Montgomery identity');return 0
        e=self.exponents[vs[0].symbol]
        require([v.symbol for v in vs]==[f'E{e}w{i}' for i in range(6)],'mixed Montgomery value');return e
    def emit(self,obj,e):
        require(obj in self.pool,'unowned product destination')
        # Successful wrappers expand their destination to six limbs before
        # writing. Existing live limbs in aliased inputs have already been read.
        self.grow(obj,6)
        self.store(obj+8,constant(6,32));self.store(obj+16,constant(0,32))
        words=[Value(i+1,64,f'E{e}w{i}') for i in range(6)];self.exponents[words[0].symbol]=e
        storewords(self,self.addr(self.load(obj,64)),words)
    def context(self):
        require(self.exact(MOD)==self.exact(MONT+24)==P and self.exact(MONT)==R**2%P and self.load(MONT+8,32)==constant(6,32)
                and self.addr(self.load(MONT+72,64))*P%B==B-1,'wrong field context parameters')
    def decoded(self,exponent,fixed):
        require(exponent==P-2 and self.returned is None,'final field exponent')
        self.returned=exponent;self.grow(self.dest,6);self.store(self.dest+8,constant(6 if fixed else self.topout,32));self.store(self.dest+16,constant(0,32))
        storewords(self,self.addr(self.load(self.dest,64)),[Value(i,64,f'final{i}') for i in range(6)])
    def hook(self,_,pc):
        name=self.names[pc];self.sites[name]+=1
        result=None;site=self.addr(self.read('x30'))-4
        if self.fail==site and name in ('BN_from_montgomery','bn_to_mont_fixed_top','bn_mul_mont_fixed_top','bn_mod_exp_mont_fixed_top','BN_CTX_get'):
            self.issue=site;callee(self,constant(0));return True
        if name=='BN_CTX_start':
            require(self.args(1)==[CTX],'start context');self.depth+=1
        elif name=='BN_CTX_end':
            require(self.args(1)==[CTX] and self.depth>0,'end context');self.depth-=1
        elif name=='BN_CTX_get':
            require(self.args(1)==[CTX] and self.depth in (1,2),'reserve')
            obj=POWER if self.depth==1 else POOL+len(self.pool)*0x1000
            if obj!=POWER:
                self.pool.append(obj);self.descriptor(obj,0)
                self.store(obj+12,constant(12 if self.storage_mode==1 else 0,32))
                if self.storage_mode!=1:self.store(obj,constant(0))
            result=constant(obj)
        elif name=='BN_CTX_free':require(self.args(1)==[0],'freed original caller context')
        elif name in ('bn_expand2','bn_wexpand'):
            obj,w=self.args(2);require(obj in (POWER,*self.pool) and 0<=w<=6,'capacity')
            self.grow(obj,w);result=constant(obj)
        elif name=='BN_mod_exp_mont':
            require(self.args(6)==[self.dest,BASE,POWER,MOD,CTX,MONT] and self.depth==1 and self.exact(POWER)==P-2 and self.exact(MOD)==P
                    and self.load(POWER+8,32)==constant(6,32) and self.load(POWER+16,32)==constant(0,32),'field exponent call source')
            require(all(self.load(obj+20,32)==Value(self.flags_in[i],32,f'flags{i}') for i,obj in enumerate((POWER,BASE,MOD))),
                    'callback constructed different input flags')
            self.context();self.boundary=site;return False
        elif name=='bn_mod_exp_mont_fixed_top':
            require(any(self.flags_in) and self.args(6)==[self.dest,BASE,POWER,MOD,CTX,MONT],'wrong fixed dispatch')
            self.fixed=True;self.decoded(P-2,True);result=constant(1)
        elif name=='BN_ucmp' and self.args(2)==[BASE,MOD]:
            require(self.load(BASE+8,32)==constant(self.width,32) and self.load(BASE+16,32)==constant(0,32),'input shape')
            # Prior comparison theorem for a normalized nonnegative base below P.
            result=constant(0xffffffff)
        elif name=='bn_to_mont_fixed_top':
            d,a,mc,ctx=self.args(4);require(a==BASE and mc==MONT and ctx==CTX and d==self.pool[2] and self.depth==2,'base conversion')
            require(all(v.symbol==f'base{i}' for i,v in enumerate(ldwords(self,buf(BASE),self.width))),'changed input')
            self.emit(d,1);result=constant(1)
        elif name=='bn_mul_mont_fixed_top':
            d,a,b,mc,ctx=self.args(5);require((mc,ctx)==(MONT,CTX) and a in self.pool and b in self.pool,'wrong product context')
            x,y=self.power(a),self.power(b);self.events.append((site,x,y));self.emit(d,x+y);result=constant(1)
        elif name=='BN_is_bit_set':
            obj,bit=self.args(2);require(obj==POWER and bit<384,'wrong exponent bit address');self.bitchecks.append(bit);return False
        elif name=='BN_from_montgomery':
            d,a,mc,ctx=self.args(4);require((d,a,mc,ctx)==(self.dest,self.pool[1],MONT,CTX),'wrong decode')
            self.decoded(self.power(a),False);result=constant(1)
        elif name=='bn_correct_top' and self.args(1)==[self.dest] and self.fixed:
            require(self.load(self.dest+8,32)==constant(6,32) and ldwords(self,self.addr(self.load(self.dest,64)),6)[0].symbol=='final0','fixed result changed')
            self.store(self.dest+8,constant(self.topout,32));self.norm.append(site)
        elif name in ('ERR_new','ERR_set_debug','ERR_set_error'):
            require(self.topout==0 or self.fail is not None,'unexpected error path');self.rejections+=1
        else:return False
        callee(self,result);return True
    def run_all(self,solver):
        pc=self.pcs['ossl_ec_GFp_mont_field_inv']
        while pc!=EXIT:
            require(self.steps<90000,'unbounded path');self.steps+=1;self.touched.add(pc)
            try:pc=self.step(pc,self.hook)
            except (KeyError,ValueError,AssertionError) as exc:raise ValueError(f'at {pc:#x} {self.code[pc]}: {exc}') from exc
        abi(self);require(self.depth==0,'unbalanced callback')
        if self.guards:
            # Opaque residue limbs must never control this path. Only include
            # definitions reachable from the actual path predicates.
            pat=r'\bt\d+\b'
            used=set(re.findall(pat,' '.join(self.guards)));reachable=[]
            for line in reversed(self.defs):
                var=line.split()[1]
                if var in used:reachable.append(line);used.update(re.findall(pat,line))
            solve(solver,'QF_BV',self.decls+list(reversed(reachable)),self.facts,conjunction(self.guards))
        if self.fail is not None:
            require(self.issue==self.fail and self.read('w0')==constant(0,32),'failed operation accepted');return
        require(self.boundary==0x3cc9d8 and self.fixed==any(self.flags_in) and self.returned==P-2 and self.norm==([0x3a3de0] if self.fixed else []),'wrong end-to-end field power')
        require(self.load(self.dest+8,32)==constant(self.topout,32) and self.load(self.dest+16,32)==constant(0,32) and
                [v.symbol for v in ldwords(self,self.addr(self.load(self.dest,64)),6)]==[f'final{i}' for i in range(6)],'caller result object')
        require(self.read('w0')==constant(int(self.topout>0),32) and (self.rejections>0)==(self.topout==0),'zero class or success')
        return {'products':len(self.events),'sites':dict(Counter(hex(e[0]) for e in self.events)),
                'bit_queries':len(self.bitchecks),'bits_sha256':sha256(bytes().join(b.to_bytes(2,'little') for b in self.bitchecks)).hexdigest(),
                'events_sha256':sha256(json.dumps(self.events,separators=(',',':')).encode()).hexdigest(),'storage_gets':self.sites['BN_CTX_get']}
