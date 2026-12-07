"""Resource projection of concrete encoded-field calls on every input top pair."""
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'client-p384-mont-short'))
import check_short as short
from check_short import base, parent, P, SYMS
from short_route import A,B,MONT,CTX,TMP,EXTRA,OUT,GROUP,BUF,FIELD,SQUARE
from encode import EncodeMachine
from layout import initialize,abi,callee,SP,require
from machine import constant,Value

RRDATA=0x380000
ENTRY_ENCODE='ossl_ec_GFp_mont_field_encode'


def resource_walk(code,pcs,entry,a,b,shrink=None):
    machine=EncodeMachine(code);initialize(machine)
    same=entry==SQUARE
    rhs=A if same else MONT if entry==ENTRY_ENCODE else B
    dst=OUT if same else A
    require(not same or a==b,'square must have one source')
    require(entry!=ENTRY_ENCODE or b==6,'selected RR physical top is six')
    ptrs={o:BUF[o] for o in (A,B,OUT,TMP,EXTRA)}
    ptrs[MONT]=RRDATA
    caps={A:6,B:6,OUT:6,TMP:12,EXTRA:0,MONT:6}
    if shrink:caps[shrink[0]]=shrink[1]
    tops={A:a,B:b,OUT:0,TMP:0,EXTRA:0,MONT:6}
    # Caps here are lower bounds. Keep the actual descriptor field symbolic;
    # branches outside the capacity lemma may not depend on a chosen value.
    cap_terms={o:Value(caps[o],32,f'actual_capacity_{o}') for o in tops}
    pointer_terms={o:constant(ptrs[o]) for o in tops}
    pointer_terms[EXTRA]=Value(0,64,'unused_additional_scratch_backing')
    for o in tops:
        machine.store(o,pointer_terms[o]);machine.store(o+8,constant(tops[o],32))
        machine.store(o+12,cap_terms[o]);machine.store(o+16,constant(0,32))
        value=((1<<768)%P) if o==MONT else 0
        for j in range(tops[o]):
            term=constant(value>>(64*j)) if o==MONT else Value(j+13,64,f'input{o}_{j}')
            machine.store(ptrs[o]+8*j,term)
    machine.store(GROUP+120,constant(MONT));machine.store(MONT+24,constant(BUF[MONT]))
    machine.store(MONT+32,constant(6,32));machine.store(MONT+40,constant(0,32))
    machine.store(MONT+72,constant((-pow(P,-1,1<<64))%(1<<64)))
    for i in range(6):machine.store(BUF[MONT]+8*i,constant(P>>(64*i)))
    args=(GROUP,dst,A,CTX) if entry in (SQUARE,ENTRY_ENCODE) else (GROUP,dst,A,rhs,CTX)
    for i,v in enumerate(args):machine.set(f'x{i}',v)
    machine.writable=[(SP-1536,SP),(dst,dst+24),(ptrs[dst],ptrs[dst]+48),
                      (TMP,TMP+24),(ptrs[TMP],ptrs[TMP]+96)]
    events=[];frames=[];active=[];requests=[];computed=False;normalized=False
    product_top=a+b if a and b else 0
    read=lambda n:[machine.addr(machine.read(f'x{i}')) for i in range(n)]
    def storage(obj,n):
        if not 0<=n<=caps[obj]:raise ValueError('capacity too small for actual arithmetic request')
        require(machine.load(obj,64)==constant(ptrs[obj]) and machine.load(obj+12,32)==cap_terms[obj],
                'descriptor lost retained backing')
        requests.append(('product' if obj==TMP else 'output',n))
    def materialize(obj,n):
        for j in range(n):machine.store(ptrs[obj]+8*j,Value(j+1,64,f'computed{obj}_{j}'))
    def hook(_,pc):
        nonlocal computed,normalized
        name=pcs.by_pc[pc];ret=None
        if name.startswith('BN_CTX_'):
            require(read(1)==[CTX],'other context')
            if name=='BN_CTX_start':
                events.append('S');frames.append(len(active))
            elif name=='BN_CTX_get':
                events.append('G');require(frames and len(active)<2,'more than two nested temporaries')
                active.append(TMP if not active else EXTRA);ret=constant(active[-1])
            elif name=='BN_CTX_end':
                events.append('E');del active[frames.pop():]
            else:raise ValueError('unaccounted context service')
        elif name=='bn_wexpand':
            obj,n=read(2);require(obj in (TMP,dst),'unexpected growth target')
            storage(obj,n)
            # Actual no-call leaf is checked with arbitrary signed capacities.
            ret=constant(obj)
        elif name=='bn_mul_mont':
            require(read(6)==[ptrs[dst],ptrs[A],ptrs[rhs],BUF[MONT],MONT+72,6] and a==b==6,
                    'six-word core operands')
            require(not active and not frames and requests==[('output',6)],'fast setup')
            materialize(dst,6);computed=True;ret=constant(1)
        elif name in ('bn_mul_normal','bn_sqr_normal','bn_sqr_comba4'):
            require(bool(product_top) and active and active[0]==TMP and
                    machine.load(TMP,64)==constant(ptrs[TMP]),'invalid scratch for exact product')
            if not same:
                require(read(5)==[ptrs[TMP],ptrs[A],a,ptrs[rhs],b] and name=='bn_mul_normal','multiply inputs')
            else:
                require(active==[TMP,EXTRA] and name==('bn_sqr_comba4' if a==4 else 'bn_sqr_normal'),
                        'wrong square variant')
                require(read(2)==[ptrs[TMP],ptrs[A]],'square inputs')
                if a!=4:require(read(4)[2:]==[a,machine.addr(machine.read('sp'))],'nonlocal square scratch')
            materialize(TMP,product_top);computed=True
        elif name=='bn_from_montgomery_word':
            require(read(3)==[dst,TMP,MONT] and active==[TMP] and len(frames)==1 and
                    machine.load(TMP+8,32)==constant(product_top,32) and computed==bool(product_top),
                    'word reduction operands')
            # The pinned reducer prologue, six rounds and ending certify these
            # exact requests and no others on the selected width. See reducer().
            storage(TMP,12);storage(dst,6)
            materialize(dst,6);machine.store(dst+8,constant(6,32));machine.store(dst+16,constant(0,32));ret=constant(1)
        elif name=='bn_correct_top':
            require(read(1)==[dst] and machine.load(dst+8,32)==constant(6,32) and not normalized,'normalization')
            machine.store(dst+8,Value(3,32,'normalized'));normalized=True
        else:return False
        callee(machine,ret);return True
    machine.run(pcs[entry],short.base.words.EXIT,hook);abi(machine)
    require(not machine.guards and machine.read('w0').value==1 and normalized and not active and not frames,
            'resource path depends on operand data or does not complete')
    for o in tops:
        require(machine.load(o,64)==pointer_terms[o] and machine.load(o+12,32)==cap_terms[o],'changed backing')
    return ''.join(events),requests
