"""Linked ARM64 cuts for ordered magnitudes and signed modular subtraction."""
from pathlib import Path
import importlib.util
import sys

HERE=Path(__file__).resolve().parent
ADD=HERE.parent/'client-p384-field-add/native.py'
spec=importlib.util.spec_from_file_location('sibling_field_sum',ADD)
shared=importlib.util.module_from_spec(spec)
spec.loader.exec_module(shared)
from machine import Slice, Counterexample, region, cell, setmem, slot

put,registers,until,resume,preserved=shared.put,shared.registers,shared.until,shared.resume,shared.preserved
P=shared.P
BASE=1<<64
LIMIT=1<<384
QUICK,ADD,SUB,USUB,WORDS,CMP,EXPAND,ZERO=0x3a7efc,0x3a0880,0x3a0b68,0x3a0a74,0x3a1190,0x3a6fec,0x3a6838,0x3a76ec
RETURN=0x64000200
MODES=('separate','left','right')
PAIRS=[(29,30),(24,23),(22,21),(20,19)]


def assign(s,ptr,n,value):
    for i in range(n):
        setmem(s,ptr+8*i,s.a.extract(64*i+63,64*i,value))


def load(s,ptr,n):
    words=[cell(s,ptr+8*i,8) for i in reversed(range(n))]
    return words[0] if n==1 else s.a.concat(words)


def select(mode,out,left,right):
    return left if mode=='left' else right if mode=='right' else out


def word_block(image,n,mode):
    s=Slice(image,WORDS)
    lr=s.symbol('return_pc',RETURN)
    old=preserved(s)
    s.domain.append(lr!=0)
    sp=s.word('sp')
    args=[]
    for j in range(3):
        args.append(region(s,'word_array_'+str(j),0x52000000+j*0x1000,8*n,('left','right','separate')[j]==mode) if n else s.symbol('unused_'+str(j),j))
    left,right,fresh=args
    out=select(mode,fresh,left,right)
    words=[]
    for j in range(n):
        a=s.symbol(f'left_original_{j}',j+1)
        b=s.symbol(f'right_original_{j}',j+2)
        setmem(s,left+8*j,a);setmem(s,right+8*j,b)
        words.append((a,b))
    for k,v in dict(x0=out,x1=left,x2=right,x3=n,x30=lr).items():put(s,k,v)
    incoming=s.bv(0)
    boundaries=([0x3a11e0,0x3a1200,0x3a1220,0x3a124c] if n>=4 else [])+[0x3a1280]*(n%4)
    if len(boundaries)!=n:raise ValueError('wrong original word decomposition')
    last=s.bv(0)
    finished_words=[]
    for j,pc in enumerate(boundaries):
        until(s,pc)
        a,b=words[j]
        result=a-b-incoming
        borrow=s.a.ite(s.a.lor([s.a.bvult(a,b),s.a.land([a==b,incoming==1])]),s.bv(1),s.bv(0))
        s.add('ordered single-word difference',cell(s,out+8*j,8),result)
        finished_words.append(result)
        parts={0x3a11e0:['negative_x8'],0x3a1200:['x9','x10'],0x3a1220:['x8','x10']}.get(pc,['x8'])
        actual=[-s.word('x8') if part=='negative_x8' else s.word(part) for part in parts]
        for bit in actual:s.add('each physical borrow fragment is binary',s.a.ite(s.a.bvule(bit,s.bv(1)),s.bv(1),s.bv(0)),1)
        s.add('sum of borrow fragments equals exact unsigned borrow',sum(actual[1:],actual[0]),borrow)
        if j+1==n:
            last=borrow
        else:
            # Forget the old fragments only after proving their interface.
            # Every old physical split can instantiate the fresh binary pair.
            fresh_parts=[s.symbol(f'next_fragment_{j}_{h}',int(bit.evaluate()),1) for h,bit in enumerate(actual)]
            extended=[s.a.zx(63,q) for q in fresh_parts]
            incoming=sum(extended[1:],extended[0])
            s.domain.append(s.a.bvule(incoming,s.bv(1)))
            for part,q in zip(parts,extended):
                put(s,'x8' if part=='negative_x8' else part,-q if part=='negative_x8' else q)
        # The short tail returns to this same boundary after its next word.
        if pc==0x3a1280:shared.touch(s,s.step(pc,shared.REGS))
    until(s,lr)
    registers(s,sp=sp,x0=last,**old)
    for j,expected in enumerate(finished_words):
        s.add('completed column retains its signed-borrow result on return',cell(s,out+8*j,8),expected)
    s.discharged()
    return len(s.claims)


def prologue(image,mode,fail):
    s=Slice(image,USUB)
    stack=region(s,'stack',0x51000000,64)
    left=region(s,'larger_descriptor',0x52000000,24)
    right=region(s,'smaller_descriptor',0x52001000,24)
    fresh=region(s,'destination',0x52002000,24)
    out=select(mode,fresh,left,right)
    n=s.symbol('larger_top',5);m=s.symbol('smaller_top',3)
    s.domain.extend([s.a.bvule(m,n),s.a.bvule(n,s.bv(6)),(stack&15)==0])
    sp=stack+64
    lr=s.symbol('caller_lr',RETURN)
    old=preserved(s)
    setmem(s,left+8,s.a.extract(31,0,n));setmem(s,right+8,s.a.extract(31,0,m))
    for r,v in dict(sp=sp,x0=out,x1=left,x2=right,x30=lr).items():put(s,r,v)
    until(s,EXPAND)
    registers(s,x0=out,x1=n)
    resume(s,0x3a0aac,0 if fail else out)
    if fail:
        until(s,lr)
        registers(s,sp=sp,x0=0,**old)
    else:
        # All operand pointers are reloaded after successful expansion. If the
        # output aliases an input, its relocated pointer is used for both.
        ap=s.symbol('larger_post_expansion',0x53000000)
        bp=s.symbol('smaller_post_expansion',0x53001000)
        op=select(mode,s.symbol('fresh_post_expansion',0x53002000),ap,bp)
        for obj,p in [(out,op),(left,ap),(right,bp)]:setmem(s,obj,p)
        until(s,WORDS)
        registers(s,x0=op,x1=ap,x2=bp,x3=m,x19=out,x20=n,x21=m,x22=op,x23=ap,x24=n-m,sp=stack,x29=stack,x30=0x3a0acc)
        for j,pair in enumerate(PAIRS):
            for k,r in enumerate(pair):
                s.add('original saved frame',cell(s,stack+16*j+8*k,8),lr if r==30 else old['x'+str(r)])
    s.discharged()
    return len(s.claims)


def high_tail(image,count,alias):
    s=Slice(image,0x3a0acc)
    m=s.symbol('overlap_count',0 if count==6 else 1)
    s.domain.append(s.a.bvule(m,s.bv(6-count)))
    before=s.symbol('incoming_low_block_borrow',1,1)
    src=region(s,'high_source',0x53000000,count*8,alias) if count else s.symbol('unused_source',0x54000000)
    out=src if alias else (region(s,'high_destination',0x55000000,count*8) if count else s.symbol('unused_destination',0x55000000))
    if count:
        value=s.symbol('remaining_high_words',0,64*count)
        assign(s,src,count,value)
    for r,v in dict(x0=s.a.zx(63,before),x20=m+count,x21=m,x22=out-8*m,x23=src-8*m,x24=count).items():put(s,r,v)
    keep={r:s.word(r) for r in ('sp','x19','x20','x21','x22','x23','x24','x29','x30')}
    until(s,0x3a0afc)
    registers(s,x8=out+8*count,x0=(s.a.ite(value==0,s.a.zx(63,before),s.bv(0)) if count else s.a.zx(63,before)),**keep)
    if count:s.add('propagated borrow across all remaining words',load(s,out,count),value-s.a.zx(64*count-1,before))
    s.discharged()
    return len(s.claims)


def normalize(image,n,k):
    s=Slice(image,0x3a0afc)
    stack=region(s,'original_live_frame',0x51000000,64)
    obj=region(s,'destination_descriptor',0x52000000,24)
    output=region(s,'original_difference',0x53000000,n*8,False) if n else s.symbol('empty_output',0)
    lr=s.symbol('caller_return',RETURN)
    old=preserved(s)
    for j,pair in enumerate(PAIRS):
        for h,r in enumerate(pair):
            setmem(s,stack+16*j+8*h,lr if r==30 else old['x'+str(r)])
    if n:
        v=s.symbol('packed_subtraction_result',0 if k==0 else BASE**(k-1),64*n)
        if k<n:s.domain.append(s.a.bvult(v,s.bv(BASE**k,64*n)))
        if k:s.domain.append(s.a.bvuge(v,s.bv(BASE**(k-1),64*n)))
        assign(s,output,n,v)
    for r,val in dict(sp=stack,x8=output+8*n,x19=obj,x20=n).items():put(s,r,val)
    until(s,lr)
    registers(s,sp=stack+64,x0=1,**old)
    s.add('normalized unsigned magnitude top',cell(s,obj+8,4),k)
    s.add('nonnegative unsigned result',cell(s,obj+16,4),0)
    if n:s.add('normalization preserved every difference limb',load(s,output,n),v)
    s.discharged()
    return len(s.claims)


def wrapper(image,mode,order,failure=0):
    s=Slice(image,QUICK)
    stack=region(s,'both_caller_frames',0x51000000,112)
    left=region(s,'first_operand',0x52000000,24,mode in ('left','in_place_equal')); right=left if mode in ('equal','in_place_equal') else region(s,'second_operand',0x52001000,24,mode=='right')
    out=select(mode,region(s,'destination',0x52002000,24),left,right)
    if mode=='in_place_equal':out=left
    prime=region(s,'group_prime',0x52003000,24,False)
    sp=stack+112
    s.domain.append((sp&15)==0)
    lr=s.symbol('wrapper_return',RETURN)
    old=preserved(s)
    a=s.symbol('initial_a',3 if order=='gt' else 1,384)
    b=a if right is left else s.symbol('initial_b',1 if order=='gt' else 2 if order=='lt' else 1,384)
    p=s.bv(P,384)
    s.domain.extend([s.a.bvult(a,p),s.a.bvult(b,p),{'gt':s.a.bvugt(a,b),'lt':s.a.bvult(a,b),'eq':a==b}[order]])
    def physical_top(value):
        top=s.bv(0,32)
        for j in range(6):
            top=s.a.ite(s.a.bvuge(value,s.bv(BASE**j,384)),s.bv(j+1,32),top)
        return top
    magnitudes={left.evaluate():a,right.evaluate():b,prime.evaluate():p}
    for obj,val in ((left,a),(right,b),(prime,p)):setmem(s,obj+8,physical_top(val))
    setmem(s,left+16,s.bv(0,32));setmem(s,right+16,s.bv(0,32));setmem(s,prime+16,s.bv(0,32))
    for r,val in dict(sp=sp,x0=out,x1=left,x2=right,x3=prime,x30=lr).items():put(s,r,val)
    comparisons=0;subs=0;zeroed=False
    for _ in range(180):
        pc=s.word('pc').evaluate()
        if pc==lr.evaluate():break
        if pc==CMP:
            correcting=comparisons==1
            first,second=(out,prime) if correcting else (left,right)
            registers(s,pc=CMP,x0=first,x1=second)
            x,y=magnitudes[first.evaluate()],magnitudes[second.evaluate()]
            s.add('physical top of first comparison argument',cell(s,first+8,4),physical_top(x))
            s.add('physical top of second comparison argument',cell(s,second+8,4),physical_top(y))
            if correcting:s.add('negative magnitude is strictly below the prime',s.a.ite(s.a.bvult(x,y),s.bv(1),s.bv(0)),1)
            # Only the comparison sign/zero is guaranteed by BN_ucmp.
            pos=s.symbol('any_positive_compare_'+str(comparisons),3,32)
            neg=s.symbol('any_negative_compare_'+str(comparisons),0xfffffffd,32)
            s.domain.extend([s.a.bvsgt(pos,s.bv(0,32)),s.a.bvslt(neg,s.bv(0,32))])
            code=s.a.ite(x==y,s.bv(0,32),s.a.ite(s.a.bvult(x,y),neg,pos))
            resume(s,0x3a0950 if correcting else 0x3a0ba8,s.a.zx(32,code))
            comparisons+=1
        elif pc==USUB:
            first,second=(prime,out) if subs else (left,right) if order=='gt' else (right,left)
            registers(s,pc=USUB,x0=out,x1=first,x2=second)
            x,y=magnitudes[first.evaluate()],magnitudes[second.evaluate()]
            s.add('unsigned callee receives greater magnitude first',s.a.ite(s.a.bvuge(x,y),s.bv(1),s.bv(0)),1)
            subs+=1
            resume(s,0x3a09b4 if subs==2 else 0x3a0bc4 if order=='gt' else 0x3a0ca4,0 if subs==failure else 1)
            if subs!=failure:
                magnitudes[out.evaluate()]=x-y
                setmem(s,out+8,physical_top(x-y));setmem(s,out+16,s.bv(0,32))
        else:
            if pc==ZERO:
                registers(s,x0=out)
                magnitudes[out.evaluate()]=s.bv(0,384)
                zeroed=True
            if pc==ADD:registers(s,x0=out,x1=out,x2=prime)
            if pc==SUB:registers(s,x0=out,x1=left,x2=right)
            shared.touch(s,s.step(pc,shared.REGS))
    else:raise ValueError('unexpected field wrapper path')
    need=1 if failure==1 else (2 if order=='lt' else 1 if order=='gt' else 0)
    if (subs,comparisons,zeroed)!=(need,1+int(need==2),order=='eq'):raise ValueError('unexpected compare/subtract sequence')
    registers(s,pc=lr,sp=sp,x0=0 if failure else 1,**old)
    if not failure:
        s.add('normalized positive field result',cell(s,out+16,4),0)
        if zeroed:s.add('zero output physical top',cell(s,out+8,4),0)
        z=magnitudes[out.evaluate()]
        s.add('canonical result top for exact returned limbs',cell(s,out+8,4),physical_top(z))
        s.add('field difference or its prime correction',z,s.a.ite(s.a.bvuge(a,b),a-b,p-(b-a)))
        s.add('result strictly below original prime',s.a.ite(s.a.bvult(z,p),s.bv(1),s.bv(0)),1)
    s.discharged()
    return len(s.claims)
