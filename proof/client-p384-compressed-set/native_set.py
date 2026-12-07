"""Selected compressed-coordinate setter and the p == 3 mod 4 square-root branch."""
from pathlib import Path
import sys
import struct

HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(HERE.parent/'client-p384-field-half'),str(HERE.parent/'client-p384')]
from half_native import Slice as BaseSlice,Counterexample,region,cell,setmem,put,registers,preserved,resume,walk,assign,load,P,RETURN
from dispatch import B,GROUP_METHOD,NID,relro

SET,PRIME_SET,AFFINE,SQRT,CMP=0x3c9ad0,0x3d0708,0x3c73f4,0x3ae070,0x3a70b8
NEW,START,GET,END,FREE=0x3a2b84,0x3a2e1c,0x3a2fc4,0x3a2f38,0x3a2c8c
NNMOD,SQUARE,MUL,DOUBLE,ADD,SUB=0x3a7950,0x3a80ac,0x3a7f88,0x3a8108,0x3a7c80,0x3a7efc
ODD,ZERO,ONE,USUB=0x3a7810,0x3a63a4,0x3a7730,0x3a0a74
DECODE,MARK,CLEAR,PEEK,POP=0x3ccaac,0x3ea10c,0x3ea2f0,0x3e94f8,0x3ea154
ERR_NEW,ERR_DEBUG,ERR_SET=0x3e9cec,0x3e9de0,0x3e9ee0
SET_WORD,RSHIFT,ADD_WORD,EXP,KRON=0x3a68b4,0x3ad844,0x3aebd8,0x3a37f8,0x3ae790
E=(P+1)//4
MASK=(1<<64)-1


class Slice(BaseSlice):
    """Zero-extended magnitude views must never license an inactive native read."""
    def __init__(self,image,pc):
        super().__init__(image,pc)
        self.packed_views={}

    def step(self,pc,writable):
        ins=super().step(pc,writable)
        for mem,_ in ins.getLoadAccess():
            addr=mem.getAddress()
            for base,obj in self.packed_views.items():
                if base<=addr<base+48:
                    live=self.a.zx(32,cell(self,obj+8,4))*8
                    inside=self.a.bvule(self.bv(addr-base+mem.getSize()),live)
                    self.add('original load within normalized magnitude',self.a.ite(inside,self.bv(1),self.bv(0)),1)
        return ins


class State:
    def __init__(self,image,pc,size):
        self.s=Slice(image,pc)
        self.frame=region(self.s,'live_frame',0x51000000,size)
        self.sp=self.frame+size
        self.s.domain.append((self.sp&15)==0)
        self.lr=self.s.symbol('caller_return',RETURN)
        put(self.s,'sp',self.sp);put(self.s,'x30',self.lr)
        self.old=preserved(self.s)
        self.serial=0
        self.calls=[]

    def obj(self,name,n=24):
        self.serial+=1
        return region(self.s,name,0x52000000+self.serial*0x1000,n)

    def start(self,*args):
        registers_in(self.s,*args)

    def at(self,pc,lr,*args):
        walk(self.s,pc)
        registers(self.s,x30=lr,**{f'x{i}':v for i,v in enumerate(args)})
        self.calls.append(pc)

    def call(self,pc,lr,result,*args):
        self.at(pc,lr,*args)
        resume(self.s,lr,result)

    def finish(self,result):
        walk(self.s,self.lr)
        registers(self.s,x0=result,sp=self.sp,**self.old)
        self.s.discharged()
        return len(self.s.claims)


def registers_in(s,*values):
    for i,v in enumerate(values):put(s,f'x{i}',v)


def top(s,v):
    u=s.bv(0,32)
    for j in range(6):u=s.a.ite(s.a.bvuge(v,s.bv(1<<(64*j),384)),s.bv(j+1,32),u)
    return u


def store_bn(st,obj,limbs,v):
    s=st.s
    setmem(s,obj,limbs);setmem(s,obj+8,top(s,v));setmem(s,obj+16,s.bv(0,32))
    assign(s,limbs,6,v)
    s.packed_views[limbs.evaluate()]=obj


def wrap(image,named):
    st=State(image,SET,16);s=st.s
    g=st.obj('group',184);pt=st.obj('point',48);x=st.obj('X')
    ctx=s.symbol('supplied_context_or_null',0)
    bit=s.symbol('public_bit',1,1)
    tab=st.obj('selected_relro_method_view',416)
    # This logically relocated view has exactly the bytes of the immutable
    # selected method. No code here compares the table address with an absolute.
    original=relro(image,GROUP_METHOD,416)
    if original[:8]!=bytes.fromhex('0100000096010000') or original[136:144]!=bytes(8):raise ValueError('different named dispatch')
    setmem(s,tab,s.bv(int.from_bytes(original[:8],'little')));setmem(s,tab+136,s.bv(0))
    setmem(s,g,tab);setmem(s,pt,tab);setmem(s,g+32,s.bv(NID,32));setmem(s,pt+8,s.bv(NID if named else 0,32))
    st.start(g,pt,x,s.a.zx(63,bit),ctx)
    walk(s,PRIME_SET);registers(s,x0=g,x1=pt,x2=x,x3=s.a.zx(63,bit),x4=ctx,x30=st.lr,sp=st.sp,**st.old)
    s.discharged();return len(s.claims)


def add_poly(a,b,sign=1):
    return tuple((x+sign*y)%P for x,y in zip(a,b,strict=True))


def mul_poly(a,b):
    out=[0]*7
    for i,aa in enumerate(a):
        for j,bb in enumerate(b):out[i+j]+=aa*bb
    if any(out[4:]):raise ValueError('different native polynomial degree')
    return tuple(z%P for z in out[:4])


X=(0,1,0,0)
RHS=(B,P-3,0,1)


def setter(image,bit,result,allocated=False,failure=None):
    """Follow original instructions with a polynomial ledger on the BIGNUM operands."""
    st=State(image,PRIME_SET,96);s=st.s
    g=st.obj('group',184);pt=st.obj('point',48);sx=st.obj('original_X')
    ctx=st.obj('active_context');lib=st.obj('library_context')
    prime=st.obj('field');bmont=st.obj('encoded_B');tab=st.obj('relro_method',416)
    tmp,work,saved,y=[st.obj(f'temporary_{i}') for i in range(4)]
    data=st.obj('root_words',48)
    public_x=s.symbol('canonical_public_X',7,384)
    s.domain.append(s.a.bvult(public_x,s.bv(P,384)))
    xdata=st.obj('public_X_words',48);savedbuf=st.obj('saved_X_words',48)
    bbuf=st.obj('group_B_words',48);pbuf=st.obj('field_prime_words',48)
    encoded_b=(B*(1<<384))%P
    store_bn(st,sx,xdata,public_x);store_bn(st,bmont,bbuf,s.bv(encoded_b,384))
    store_bn(st,prime,pbuf,s.bv(P,384))
    table=relro(image,GROUP_METHOD,416)
    if struct.unpack_from('<Q',table,288)[0]!=DECODE:raise ValueError('changed field decode slot')
    for obj,offset,v in [(g,0,tab),(g,64,prime),(g,104,bmont),(g,112,s.bv(1,32)),
                          (g,168,lib),(tab,288,s.bv(DECODE))]:setmem(s,obj+offset,v)
    st.start(g,pt,sx,bit,0 if allocated else ctx)
    def ret(f):return 0 if failure==f else 1
    if allocated:st.call(NEW,0x3d074c,ctx if ret('new') else 0,lib)
    if failure=='new':return st.finish(0)
    st.call(START,0x3d0768,0,ctx)
    for i,(ptr,lr) in enumerate(zip((tmp,work,saved,y),(0x3d0770,0x3d077c,0x3d0788,0x3d0794),strict=True)):
        returned=ptr if ret('scratch') else s.symbol('unused_earlier_slot_'+str(i),0) if i<3 else 0
        st.call(GET,lr,returned,ctx)
    def finish(ok):
        st.call(END,0x3d0af4,0,ctx)
        st.call(FREE,0x3d0afc,0,ctx if allocated else 0)
        return st.finish(ok)
    if not ret('scratch'):return finish(0)
    terms={sx.evaluate():X,bmont.evaluate():(encoded_b,0,0,0)}
    def numerical(name,target,lr,args,read):
        # Reads are resolved from the live native argument registers before the
        # destination is updated. Their pointer equalities are solver obligations.
        st.at(target,lr,*args)
        v=read([terms.get(s.word(f'x{i}').evaluate()) for i in range(len(args))])
        dest=s.word('x1' if name=='decode' else 'x0').evaluate()
        resume(s,lr,ret(name))
        if ret(name):
            terms[dest]=v
            if name=='reduce':store_bn(st,saved,savedbuf,public_x)
            if name=='decode':s.add('selected coefficient original words',load(s,bbuf,6),encoded_b)
        return ret(name)
    operations=[
        ('reduce',NNMOD,0x3d07b0,(saved,sx,prime,ctx),lambda a:a[1]),
        ('square',SQUARE,0x3d07d4,(work,sx,prime,ctx),lambda a:mul_poly(a[1],a[1])),
        ('cube',MUL,0x3d07f0,(tmp,work,sx,prime,ctx),lambda a:mul_poly(a[1],a[2])),
        ('double',DOUBLE,0x3d0858,(work,saved,prime),lambda a:add_poly(a[1],a[1])),
        ('triple',ADD,0x3d0870,(work,work,saved,prime),lambda a:add_poly(a[1],a[2])),
        ('subtract',SUB,0x3d0888,(tmp,tmp,work,prime),lambda a:add_poly(a[1],a[2],-1)),
        ('decode',DECODE,0x3d092c,(g,work,bmont,ctx),lambda a:mul_poly(a[2],(pow(1<<384,-1,P),0,0,0))),
        ('constant',ADD,0x3d0944,(tmp,tmp,work,prime),lambda a:add_poly(a[1],a[2])),
    ]
    for op in operations:
        if not numerical(*op):return finish(0)
    st.call(MARK,0x3d0964,0)
    st.at(SQRT,0x3d0978,y,tmp,prime,ctx)
    if terms[s.word('x1').evaluate()]!=RHS or terms[saved.evaluate()]!=X:raise Counterexample('wrong native curve polynomial or reduced public X')
    if result in ('nonresidue','sqrt_error'):
        resume(s,0x3d0978,0)
        documented=result=='nonresidue'
        code=s.symbol('last_error_word',0x180006f if documented else 1,32)
        s.domain.append(code==0x180006f if documented else code!=0x180006f)
        st.call(PEEK,0x3d09c8,s.a.zx(32,code))
        st.call(POP if documented else CLEAR,0x3d09dc if documented else 0x3d0a7c,0)
        st.call(ERR_NEW,0x3d09e0 if documented else 0x3d0a80,0)
        st.call(ERR_DEBUG,0x3d0ad8 if documented else 0x3d0a98,0)
        st.call(ERR_SET,0x3d0ae8,0,16,110 if documented else 0x80003,0)
        return finish(0)
    resume(s,0x3d0978,y)
    # The separate BN_mod_sqrt theorem supplies an ordinary canonical candidate.
    c=s.symbol('actual_canonical_root',{'zero':0,'even':2,'odd':3}[result],384)
    s.domain.append(s.a.bvult(c,s.bv(P,384)))
    s.domain.append(c==0 if result=='zero' else c!=0)
    s.domain.append((c&1)==int(result=='odd'))
    store_bn(st,y,data,c)
    st.call(CLEAR,0x3d0980,0)
    corrected=int(result=='odd')!=bit
    walk(s,ODD);registers(s,x0=y)
    if corrected:
        walk(s,ZERO);registers(s,x0=y)
        if result=='zero':
            kr= {'symbol_error':-2,'symbol_one':1,'symbol_other':0}[failure]
            code=s.bv(kr&0xffffffff,32)
            if failure=='symbol_other':
                code=s.symbol('other_kronecker_code',0,32)
                s.domain.extend([code!=0xfffffffe,code!=1])
            st.call(KRON,0x3d0a14,s.a.zx(32,code),saved,prime,ctx)
            if kr!=-2:
                st.call(ERR_NEW,0x3d0a28 if kr==1 else 0x3d0ac0,0)
                st.call(ERR_DEBUG,0x3d0a40 if kr==1 else 0x3d0ad8,0)
                st.call(ERR_SET,0x3d0ae8,0,16,109 if kr==1 else 110,0)
            return finish(0)
        st.call(USUB,0x3d0ab4,ret('opposite'),y,prime,y)
        if not ret('opposite'):return finish(0)
        store_bn(st,y,data,s.bv(P,384)-c)
    walk(s,0x3d0990)
    walk(s,ODD);registers(s,x0=y)
    st.at(AFFINE,0x3d09b8,g,pt,saved,y,ctx)
    actual=load(s,data,6)
    expected=s.a.ite((c&1)==bit,c,s.bv(P,384)-c)
    s.add('affine receives canonical root with requested parity',actual,expected)
    s.add('actual parity handed to affine',actual&1,bit)
    s.add('root strictly below group prime',s.a.ite(s.a.bvult(actual,s.bv(P,384)),s.bv(1),s.bv(0)),1)
    s.add('affine receives all original canonical X words',load(s,savedbuf,6),public_x)
    if terms[s.word('x2').evaluate()]!=X:raise Counterexample('affine received a different abscissa')
    status=s.symbol('actual_affine_status',ret('affine'),32)
    s.domain.append(status!=0 if ret('affine') else status==0)
    resume(s,0x3d09b8,s.a.zx(32,status))
    return finish(ret('affine'))


def sqrt_path(image,kind,match=True,failure=None):
    st=State(image,SQRT,128);s=st.s
    out=st.obj('outer_candidate');arg=st.obj('outer_rhs');p=st.obj('prime');ctx=st.obj('existing_context')
    outbuf=st.obj('candidate_words',48);inbuf=st.obj('rhs_words',48);pbuf=st.obj('prime_words',48)
    slots=[st.obj(f'inner_scratch_{i}') for i in range(6)]
    base,_,e,_,square,_=slots
    basebuf=st.obj('reduced_rhs_words',48);ebuf=st.obj('exponent_words',48);zbuf=st.obj('squared_words',48)
    x=s.symbol('canonical_rhs',{'zero':0,'one':1,'small':23,'wide':1<<129}[kind],384)
    lo,hi={'zero':(0,0),'one':(1,1),'small':(2,MASK),'wide':(1<<64,P-1)}[kind]
    s.domain.extend([s.a.bvuge(x,s.bv(lo,384)),s.a.bvule(x,s.bv(hi,384))])
    store_bn(st,p,pbuf,s.bv(P,384));store_bn(st,arg,inbuf,x)
    st.start(out,arg,p,ctx)
    def success(k):return int(failure!=k)
    if kind in ('zero','one'):
        st.at(SET_WORD,0x3ae188,out,int(kind=='one'))
        if not failure:store_bn(st,out,outbuf,s.bv(int(kind=='one'),384))
        resume(s,0x3ae188,success('set_word'))
        if not failure:s.add('direct root returns RHS zero or one',load(s,outbuf,6),x)
        return st.finish(out if not failure else 0)
    st.call(START,0x3ae1ec,0,ctx)
    for i,ptr in enumerate(slots):
        returned=ptr if success('scratch') else s.symbol('unused_inner_slot_'+str(i),0) if i<5 else 0
        st.call(GET,0x3ae1f4+12*i,returned,ctx)
    def finish(ok):
        st.call(END,0x3ae1c0,0,ctx)
        return st.finish(out if ok else 0)
    if not success('scratch'):return finish(False)
    st.call(NNMOD,0x3ae264,success('reduce'),base,arg,p,ctx)
    if not success('reduce'):return finish(False)
    store_bn(st,base,basebuf,x)
    st.at(RSHIFT,0x3ae2a0,e,p,2)
    exponent=P>>s.word('x2').evaluate()
    resume(s,0x3ae2a0,success('right_shift'))
    if not success('right_shift'):return finish(False)
    st.at(ADD_WORD,0x3ae2b4,e,1)
    s.add('exponent sign cleared prior to add',cell(s,e+16,4),0)
    exponent+=s.word('x1').evaluate()
    if exponent!=E:raise Counterexample('wrong native root exponent')
    resume(s,0x3ae2b4,success('increment'))
    if not success('increment'):return finish(False)
    store_bn(st,e,ebuf,s.bv(exponent,384))
    st.at(EXP,0x3ae2d0,out,base,e,p,ctx)
    s.add('original power base under canonical reduction',load(s,basebuf,6),x)
    s.add('actual exponent argument words',load(s,ebuf,6),E)
    resume(s,0x3ae2d0,success('exp'))
    if not success('exp'):return finish(False)
    c=s.symbol('output_of_modular_power',17,384)
    s.domain.append(s.a.bvult(c,s.bv(P,384)))
    store_bn(st,out,outbuf,c)
    st.call(SQUARE,0x3ae2e8,success('square'),square,out,p,ctx)
    if not success('square'):return finish(False)
    # z denotes the canonical result of squaring the candidate. This guard
    # remains sound for every c when exponentiation supplies only a candidate.
    z=s.symbol('result_of_modular_square',x.evaluate() if match else 1,384)
    s.domain.extend([s.a.bvult(z,s.bv(P,384)),z==x if match else z!=x])
    store_bn(st,square,zbuf,z)
    st.at(CMP,0x3ae2f8,square,base)
    s.add('original squared candidate in comparison',load(s,zbuf,6),z)
    s.add('original reduced rhs in comparison',load(s,basebuf,6),x)
    nonzero=s.symbol('arbitrary_nonzero_comparison',1,32)
    s.domain.append(nonzero!=0)
    code=s.a.ite(load(s,zbuf,6)==load(s,basebuf,6),s.bv(0,32),nonzero)
    resume(s,0x3ae2f8,s.a.zx(32,code))
    if not match:
        st.call(ERR_NEW,0x3ae4e0,0);st.call(ERR_DEBUG,0x3ae4f8,0)
        st.call(ERR_SET,0x3ae508,0,3,0x6f,0)
    else:s.add('verified candidate retained at the original destination',load(s,outbuf,6),c)
    return finish(match)


def compare(image,n,m,first=-1,order=0):
    """Original positive BN_cmp over every normalized width and first mismatch."""
    s=Slice(image,CMP)
    a=region(s,'left_bn',0x52000000,24);b=region(s,'right_bn',0x52001000,24)
    lr=s.symbol('return_comparator',RETURN)
    inputs=[]
    for name,o,w,index in [('left',a,n,0),('right',b,m,1)]:
        setmem(s,o+8,s.bv(w,32));setmem(s,o+16,s.bv(0,32))
        value=0 if w==0 else 2<<(64*(w-1))
        if n==m and first>=0 and (order>0)==(index==0):value+=1<<(64*first)
        v=s.symbol(name+'_magnitude',value,384)
        low=(1<<(64*(w-1))) if w else 0
        s.domain.append(s.a.bvuge(v,s.bv(low,384)))
        if w<6:s.domain.append(s.a.bvult(v,s.bv(1<<(64*w),384)))
        if w:
            buf=region(s,name+'_words',0x53000000+index*0x1000,8*w)
            setmem(s,o,buf);assign(s,buf,w,v)
        inputs.append(v)
    a_val,b_val=inputs
    if n==m:
        if first<0:s.domain.append(a_val==b_val)
        else:
            lo=64*first;hi=lo+63
            if hi<383:s.domain.append(s.a.extract(383,hi+1,a_val)==s.a.extract(383,hi+1,b_val))
            s.domain.append((s.a.bvugt if order>0 else s.a.bvult)(s.a.extract(hi,lo,a_val),s.a.extract(hi,lo,b_val)))
    registers_in(s,a,b);put(s,'x30',lr)
    walk(s,lr)
    result=s.a.ite(a_val==b_val,s.bv(0),s.a.ite(s.a.bvugt(a_val,b_val),s.bv(1),s.bv(0xffffffff)))
    registers(s,x0=result)
    s.discharged()
    return len(s.claims)


def exponent(image,grows):
    """Compute all six exponent words from the actual prime with the linked helpers."""
    st=State(image,0x3ae288,80);s=st.s
    out=st.obj('power_result');base=st.obj('reduced_rhs');e=st.obj('exponent');p=st.obj('prime');ctx=st.obj('context')
    pb=st.obj('prime_words',48);eb=st.obj('exponent_words',48)
    store_bn(st,p,pb,s.bv(P,384))
    cap=s.symbol('original_exponent_capacity',0 if grows else 6,32)
    s.domain.extend([s.a.bvule(cap,s.bv(0x7fffffff,32)),(s.a.bvult if grows else s.a.bvuge)(cap,s.bv(6,32))])
    setmem(s,e+12,cap);setmem(s,e+8,s.bv(0,32));setmem(s,e+16,s.bv(0,32))
    if not grows:setmem(s,e,eb)
    for k,v in dict(x19=ctx,x21=out,x22=p,x23=base,x24=e,x28=1).items():put(s,k,v)
    if grows:
        st.call(0x3a6540,0x3ad888,e,e,6)
        setmem(s,e,eb);setmem(s,e+12,s.bv(6,32))
    st.at(EXP,0x3ae2d0,out,base,e,p,ctx)
    s.add('linked words of the P-384 root exponent',load(s,eb,6),E)
    s.add('root exponent normalized top',cell(s,e+8,4),6)
    s.add('root exponent sign',cell(s,e+16,4),0)
    s.discharged();return len(s.claims)


def set_word(image,grows,fail=False):
    st=State(image,SET_WORD,32);s=st.s
    out=st.obj('word_destination');buf=st.obj('single_word_storage',8)
    cap=s.symbol('old_capacity',0 if grows else 3,32)
    s.domain.extend([s.a.bvule(cap,s.bv(0x7fffffff,32)),cap==0 if grows else cap!=0])
    setmem(s,out+12,cap)
    value=s.symbol('unsigned_word',1)
    st.start(out,value)
    if grows:st.call(0x3a6540,0x3a68e0,0 if fail else out,out,1)
    if fail:return st.finish(0)
    setmem(s,out,buf)
    walk(s,st.lr)
    s.add('single returned word',cell(s,buf,8),value)
    s.add('normalized returned single word',cell(s,out+8,4),s.a.ite(value!=0,s.bv(1,32),s.bv(0,32)))
    s.add('single word return sign',cell(s,out+16,4),0)
    return st.finish(1)
