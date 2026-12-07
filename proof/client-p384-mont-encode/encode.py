"""Follow both Montgomery-encoding entries to the six-limb core or the exact-product reducer."""
from functools import lru_cache
from machine import Value,constant
from layout import LayoutMachine,initialize,abi,callee,require,aggregate,SP
from words import MASK,BASE,EXIT,solve

DEST,INPUT,MONT,CTX,TMP,SQTMP=[0x200000+i*0x1000 for i in range(6)]
BUF={ptr:0x300000+0x100*i for i,ptr in enumerate((DEST,INPUT,MONT,TMP,SQTMP))}
MODBUF=0x301000
R=1<<384


@lru_cache(maxsize=None)
def check_product(solver,decls,facts,witness,equalities,goal):
    solve(solver,'QF_LIA',list(decls),list(facts)+list(witness),'false','sat')
    # Equality is stronger without any limb or range restrictions, and the
    # linear row reconstruction then has no mixed-integer feasibility search.
    solve(solver,'QF_LIA',list(decls),list(equalities),goal)


class EncodeMachine(LayoutMachine):
    def arg(self,items,n):
        if len(items)==2 and items[1].startswith('uxtw'):
            v=self.crop(self.operand(items[0],32),n)
            shift=items[1].split()
            return self.shift(v,'lsl',constant(int(shift[1][1:],0) if len(shift)==2 else 0,n))
        return super().arg(items,n)


def nat(v):return v.symbol or str(v.value)


def encode(solver,code,pcs,m,width,entry,mode,fail=None,rr_top=None):
    machine=EncodeMachine(code);initialize(machine)
    rr=R**2%m;significant=(rr.bit_length()+63)//64
    q=significant if rr_top is None else rr_top
    require(significant<=q<=6,'invalid physical RR top')
    square=mode=='RR-input'
    require(not square or width==q,'same RR descriptor must have its actual width')
    left=MONT if square else INPUT
    out=INPUT if mode=='in-place' else DEST
    fast=(width,q)==(6,6)
    for obj,size in [(MONT,q),(INPUT,width),(DEST,0),(TMP,0),(SQTMP,0)]:
        for off,value in ((8,size),(12,max(size,6) if obj in (DEST,INPUT) else size),(16,0)):
            machine.store(obj+off,constant(value,32))
        machine.store(obj,constant(BUF[obj]))
    for off,v in ((32,6),(40,0)):machine.store(MONT+off,constant(v,32))
    machine.store(MONT+24,constant(MODBUF));machine.store(MONT+72,constant((-pow(m,-1,BASE))&MASK))
    for i in range(6):machine.store(MODBUF+8*i,constant(m>>(64*i)))
    for i in range(q):machine.store(BUF[MONT]+8*i,constant(rr>>(64*i)))
    digits=[]
    for i in range(width):
        v=Value(20+i,64,f'a{i}')
        machine.store(BUF[INPUT]+8*i,v)
        if not square:digits.append(nat(v))
    areas=[(SP-1536,SP),(out,out+24),(BUF[out],BUF[out]+48),(TMP,TMP+24),(BUF[TMP],BUF[TMP]+96),
           (SQTMP,SQTMP+24),(BUF[SQTMP],BUF[SQTMP]+96)]
    machine.writable=areas
    for i,v in enumerate((out,left,MONT,CTX)):machine.set(f'x{i}',v)
    facts=[];decls=[];rows=[];events=[];witness=[];equalities=[];scope=0;reduced=False;normalized=False
    for i,a in enumerate(digits):
        witness.append(f'(= {a} {20+i})')
        decls.append(f'(declare-const {a} Int)')
        facts.append(f'(and (<= 0 {a}) (< {a} {BASE}))')
    if digits:facts.append(f'(< 0 {digits[-1]})')
    scalar=str(rr) if square else aggregate(digits)
    facts.append(f'(< {scalar} {m})')
    rhs=f'(* {rr} {scalar})'
    def args(k):return [machine.addr(machine.read(f'x{i}')) for i in range(k)]
    def val(obj,offset):return machine.load(obj+offset,32).value
    def wide_value(i):return machine.load(BUF[TMP]+8*i,64)
    def result_words():
        for i in range(6):machine.store(BUF[out]+8*i,Value(i+1,64,f'z{i}'))
        machine.store(out+8,constant(6,32));machine.store(out+16,constant(0,32))

    def hook(_,pc):
        nonlocal scope,reduced,normalized
        name=pcs.by_pc[pc]
        ret=None
        if name=='BN_CTX_start':
            require(args(1)==[CTX],'context start');scope+=1
        elif name=='BN_CTX_end':
            require(args(1)==[CTX] and scope>0,'context end');scope-=1
        elif name=='BN_CTX_get':
            require(args(1)==[CTX] and scope in (1,2),'scratch frame')
            ret=constant(0 if (fail=='get' or fail=='square_get' and scope==2) else TMP if scope==1 else SQTMP)
        elif name=='bn_wexpand':
            obj,w=args(2)
            size=6 if fast else 2*q if square else width+q
            require((obj,w)==(out if fast else TMP,size),'incorrect destination capacity')
            if fail!='expand':machine.store(obj+12,constant(w,32))
            ret=constant(0 if fail=='expand' else obj)
        elif name in ('bn_mul_words','bn_mul_add_words') and not square:
            # The predecessor proves each actual word row, including its carry,
            # for arbitrary words. Instantiate both factors from the actual ABI.
            j=len(rows)
            longer,shorter=(left,MONT) if width>=q else (MONT,left)
            hi,lo=max(width,q),min(width,q)
            require(j<lo and (name=='bn_mul_words')==(j==0),'unexpected row operation')
            output,source,count=args(3)
            require((output,source,count)==(BUF[TMP]+8*j,BUF[longer],hi),'word row addresses')
            digit=machine.read('x3');require(digit==machine.load(BUF[shorter]+8*j,64),'wrong row multiplier')
            long_value=aggregate([nat(machine.load(source+8*i,64)) for i in range(count)])
            previous=aggregate([nat(machine.load(output+8*i,64)) for i in range(hi)]) if j else '0'
            # One factor is the concrete RR. Collapse its limb sum so these
            # digit equations are linear over unbounded integers.
            if longer==MONT:long_value=str(rr)
            long_sample=sum(machine.load(source+8*i,64).value<<(64*i) for i in range(hi))
            prior_sample=sum(machine.load(output+8*i,64).value<<(64*i) for i in range(hi)) if j else 0
            sample=long_sample*digit.value+prior_sample
            ds=[]
            for i in range(hi+1):
                tag=f'row{j}_{i}';ds.append(tag)
                decls.append(f'(declare-const {tag} Int)')
                facts.append(f'(and (<= 0 {tag}) (< {tag} {BASE}))')
                part=(sample>>(64*i))&MASK;witness.append(f'(= {tag} {part})')
                v=Value(part,64,tag)
                if i<hi:machine.store(output+8*i,v)
                else:ret=v
            equalities.append(f'(= {aggregate(ds)} (+ {previous} (* {long_value} {nat(digit)})))')
            facts.append(equalities[-1])
            rows.append(j)
        elif name=='bn_mul_mont':
            require(fast and args(6)==[BUF[out],BUF[left],BUF[MONT],MODBUF,MONT+72,6],'fast six-word kernel ABI')
            require(not reduced and val(left,8)==val(MONT,8)==6,'fast metadata')
            for i in range(6):machine.store(BUF[out]+8*i,Value(i+1,64,f'z{i}'))
            reduced=True;ret=constant(1)
        elif name=='bn_from_montgomery_word':
            require(not fast and not reduced and scope==1 and args(3)==[out,TMP,MONT],'reduction operand identity')
            top=width+q if width else 0
            require(val(TMP,8)==top and val(TMP,16)==0 and val(TMP,12)>=top and top<=12,
                    'invalid full-product scratch descriptor')
            require(val(MONT,32)==6 and val(MONT,40)==0 and machine.load(MONT+24,64).value==MODBUF and
                    machine.load(MONT+72,64).value*m%BASE==BASE-1,'wrong Montgomery context')
            require(out!=TMP and BUF[out]!=BUF[TMP] and machine.load(TMP,64).value==BUF[TMP] and
                    machine.load(out,64).value==BUF[out],'reducer needs distinct writable storage')
            if square:
                require(len(rows)==0 and sum(wide_value(i).value<<(64*i) for i in range(top))==rr*rr
                        and all(wide_value(i).symbol is None for i in range(top)),'field RR square differs')
            else:
                require(len(rows)==min(width,q),'lost product row')
            actual=aggregate([nat(wide_value(i)) for i in range(top)])
            goal=f'(= {actual} {rhs})'
            if not fail:
                # Check a nonempty premise independently of its negated conclusion.
                check_product(solver,tuple(decls),tuple(facts),tuple(witness),tuple(equalities),goal)
            if fail!='reduce':result_words()
            ret=constant(0 if fail=='reduce' else 1);reduced=True
        elif name=='bn_correct_top':
            require(entry=='BN_to_montgomery' and args(1)==[out],'wrong public normalization')
            require(val(out,8)==6 and val(out,16)==0 and all(machine.load(BUF[out]+8*i,64).symbol==f'z{i}'
                    for i in range(6)),'public normalization did not see fixed-top result')
            machine.store(out+8,Value(6,32,'normalized'));normalized=True
        else:return False
        events.append(name);callee(machine,ret);return True
    machine.run(pcs[entry],EXIT,hook);abi(machine)
    require(not machine.guards and scope==0,'unresolved data or context control')
    require(machine.read('w0').value==int(fail is None),'wrong conversion status')
    if fail:
        require(reduced==(fail=='reduce'),'failed operation reached reducer')
    else:
        require(reduced and normalized==(entry=='BN_to_montgomery') and val(out,16)==0,'bad conversion postcondition')
        require(all(machine.load(BUF[out]+8*i,64).symbol==f'z{i}' for i in range(6)),'result limb source')
        require(machine.load(out+8,32)==(Value(6,32,'normalized') if normalized else constant(6,32)),'result top')
    return dict(route='six-word' if fast else 'RR-square' if square else 'integer-product',word_rows=len(rows),
                reducer_input_top=None if fast else (width+q if width else 0),
                touched=set(machine.touched),events=events)
