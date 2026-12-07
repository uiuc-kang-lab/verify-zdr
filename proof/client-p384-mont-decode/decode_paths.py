"""Reachable entry, exact seven-word update, and returned selection."""
from decode_machine import *
from layout import abi,callee
def prologue(solver,code,pcs,mod,top,litword,fail=False,wrong=False):
    ni=(-pow(mod,-1,B))%B;m=state(code,mod,ni,top)
    vals=[m.fresh(f'entry{i}') for i in range(12)];storewords(m,WD,vals)
    m.store(0x22dd60,constant(litword));calls=[]
    def hook(mm,pc):
        require(pc==pcs['bn_wexpand'] and ptrs(m,('x0','x1'))==[SCR,12] and not calls,'scratch expansion');calls.append(pc)
        callee(m,constant(0 if fail else SCR));return True
    m.run(pcs['bn_from_montgomery_word'],EXIT if fail else ROUND,hook)
    require(len(calls)==1,'missed expansion')
    if fail:
        abi(m);require(m.addr(m.read('w0'))==0,'failed scratch expansion result');return
    require(ptrs(m,['x19','x20','x21','x22','x23','x24','x25','x26','sp','x29'])==
        [6,OUT,SCR,MD,WD,ni,6,0,SP-80,SP-80],'row entry')
    require(m.load(SCR+8,32)==constant(12,32) and m.load(SCR+16,32)==constant(0,32),'expanded scratch descriptor')
    require(m.load(SP-80,64).symbol=='saved29' and m.load(SP-72,64).value==EXIT and
            all(m.load(SP-64+8*(26-i),64).symbol==f'saved{i}' for i in range(19,27)),'entry frame')
    require(all(m.read(f'x{i}').symbol==f'saved{i}' for i in (27,28)), 'unsaved entry register')
    expected=vals[:top]+[constant(0)]*(12-top)
    if wrong:
        require(top<12,'padding control needs a discarded word')
        expected[top]=vals[top]
    m.prove_words(solver,[same(x,y) for x,y in zip(ldwords(m,WD,12),expected)],'sat' if wrong else 'unsat')
    return len(m.touched)

def row(solver,code,pcs,mod,j,wrong=False):
    ni=(-pow(mod,-1,B))%B;m=state(code,mod,ni,12)
    m.set('sp',SP-80);m.set('x29',SP-80);m.writable=[(WD+8*j,WD+8*(j+7))]
    for reg,v in {'x19':6,'x20':OUT,'x21':SCR,'x22':MD,'x23':WD+8*j,'x24':ni,'x25':6-j}.items():m.set(reg,v)
    incoming=m.fresh('previous_carry',1) if j else constant(0,1);m.put('x26',m.crop(incoming,64))
    original=[m.fresh(f'input{i}') for i in range(12)];storewords(m,WD,original)
    lows=[m.fresh(f'addword{i}') for i in range(6)];hi=m.fresh('addcarry');seen=[]
    def hook(mm,pc):
        require(pc==pcs['bn_mul_add_words'] and ptrs(m,['x0','x1','x2','x30'])==[WD+8*j,MD,6,0x3a851c] and not seen,'multiply-add arguments')
        require(ldwords(m,WD+8*j,6)==original[j:j+6] and ldwords(m,MD,6)==[constant(mod>>(64*i)) for i in range(6)],'wrong window or modulus')
        q=m.read('x3');wanted=m.op('mul',original[j],constant(ni))
        m.prove_words(solver,[same(q,wanted)]);seen.append(pc);storewords(m,WD+8*j,lows)
        callee(m,hi);return True
    m.run(m.step(ROUND,hook),ROUND if j<5 else TAIL,hook)
    require(len(seen)==1 and ptrs(m,['x19','x20','x21','x22','x23','x24','x25','sp','x29'])==
        [6,OUT,SCR,MD,WD+8*(j+1),ni,5-j,SP-80,SP-80],'incorrect round return')
    require(all(m.read(f'x{i}').symbol==f'saved{i}' for i in (27,28)),'unsaved round register')
    ext=lambda v:m.crop(v,65)
    acc=m.op('add',m.op('add',ext(hi),ext(original[j+6])),ext(incoming))
    want=original[:];want[j:j+6]=lows;want[j+6]=m.crop(acc,64)
    carry=m.crop(acc,1,64) if not wrong else constant(0,1)
    goals=[same(x,y) for x,y in zip(ldwords(m,WD,12),want)]+[same(m.read('x26'),m.crop(carry,64))]
    m.prove_words(solver,goals,'sat' if wrong else 'unsat')
    return len(m.touched)

def tail(solver,code,pcs,mod,oldcarry,borr,od,wrong=False,fail=False):
    ni=(-pow(mod,-1,B))%B;m=state(code,mod,ni,12,od)
    # Re-establish the exact spill made by the original prologue.
    m.store(SP-80,m.read('x29'));m.store(SP-72,m.read('x30'))
    for i in range(19,27):m.store(SP-64+8*(26-i),m.read(f'x{i}'))
    m.set('sp',SP-80);m.set('x29',SP-80)
    for reg,v in {'x19':6,'x20':OUT,'x21':SCR,'x22':MD,'x23':WD+48,'x24':ni,'x25':0,'x26':oldcarry}.items():m.set(reg,v)
    src=[m.fresh(f's{i}') for i in range(6)];diff=[m.fresh(f'r{i}') for i in range(6)]
    storewords(m,WD+48,src);calls=[]
    def hook(mm,pc):
        if pc==pcs['bn_wexpand']:
            require(not calls and ptrs(m,['x0','x1'])==[OUT,6],'output expansion')
            callee(m,constant(0 if fail else OUT))
        elif pc==pcs['bn_sub_words']:
            require(calls==[pcs['bn_wexpand']] and ptrs(m,['x0','x1','x2','x3'])==[od,WD+48,MD,6] and
                    ldwords(m,WD+48,6)==src,'wrong final subtraction')
            storewords(m,od,diff);callee(m,constant(borr))
        else:raise ValueError('unknown tail contract')
        calls.append(pc);return True
    m.run(TAIL,EXIT,hook);abi(m);require(m.addr(m.read('w0'))==int(not fail),'wrong result')
    if fail:
        require(calls==[pcs['bn_wexpand']],'failed output expanded');return
    require(m.load(OUT+8,32)==constant(6,32) and m.load(OUT+16,32)==constant(0,32) and len(calls)==2,'result shape')
    keep=oldcarry==0 and borr==1
    use=src if keep!=wrong else diff
    m.prove_words(solver,[same(x,y) for x,y in zip(ldwords(m,od,6),use)]+[same(x,constant(0)) for x in ldwords(m,WD+48,6)],
                  'sat' if wrong else 'unsat')
    return len(m.touched)

def subtract(solver,code,pcs,mod):
    m=DecodeMachine(code);initialize(m)
    original=[m.fresh(f'high{i}') for i in range(6)];storewords(m,WD+48,original)
    storewords(m,MD,[constant(mod>>(64*i)) for i in range(6)])
    for i,v in enumerate((OD,WD+48,MD,6)):m.set(f'x{i}',v)
    m.writable=[(OD,OD+48)];m.run(pcs['bn_sub_words'],EXIT);abi(m)
    src=joint(m,original);dst=joint(m,ldwords(m,OD,6));mc=constant(mod,384)
    m.prove_words(solver,[same(dst,m.op('sub',src,mc)),same(m.read('x0'),m.crop(m.comp('lo',src,mc),64))])
    return len(m.touched)

def wrapper(code,pcs,entry,alias,outcome):
    dest=IN if alias else OUT;m=DecodeMachine(code);initialize(m)
    for i,v in enumerate((dest,IN,MONT,CTX)):m.set(f'x{i}',v)
    m.writable=[(SP-64,SP)];calls=[]
    def hook(mm,pc):
        name={v:k for k,v in pcs.items()}[pc];a=lambda n:ptrs(m,[f'x{i}' for i in range(n)])
        if name=='BN_CTX_start':require(a(1)==[CTX] and not calls,'wrapper start');result=None
        elif name=='BN_CTX_get':require(a(1)==[CTX],'reservation context');result=constant(0 if outcome=='get' else SCR)
        elif name=='BN_copy':require(a(2)==[SCR,IN],'scratch copy');result=constant(0 if outcome=='copy' else SCR)
        elif name=='bn_from_montgomery_word':
            require(a(3)==[dest,SCR,MONT] and calls[-1]=='BN_copy','wrong source of reduction');result=constant(int(outcome!='reduce'))
        elif name=='BN_CTX_end':require(a(1)==[CTX],'wrapper release');result=None
        elif name=='bn_correct_top':require(a(1)==[dest] and calls[-1]=='BN_CTX_end','normalization');result=None
        else:raise ValueError('unidentified wrapper call')
        calls.append(name);callee(m,result);return True
    m.run(pcs[entry],EXIT,hook);abi(m)
    expect=['BN_CTX_start','BN_CTX_get']+([] if outcome=='get' else ['BN_copy'])+(['bn_from_montgomery_word'] if outcome in ('success','reduce') else [])+['BN_CTX_end']
    if entry=='BN_from_montgomery':expect+=['bn_correct_top']
    require(calls==expect and m.read('w0')==constant(int(outcome=='success'),32) and not m.guards,'wrong completion or cleanup')

def copy(solver,code,pcs,top,constant_time,need_alloc):
    m=DecodeMachine(code);initialize(m);m.set('x0',SCR);m.set('x1',IN)
    capacity=Value(top+1,32,'src_cap');dcap=Value(0 if need_alloc else top+2,32,'dst_cap')
    m.decls.extend([sym('src_cap',32),sym('dst_cap',32)])
    selected=capacity if constant_time else constant(top,32)
    if not constant_time and top==0 and need_alloc:return False
    m.facts.extend([f'(bvule {lit(top,32)} src_cap)',f'(bvule src_cap {lit(2**31-1,32)})',
                    f'(bvule dst_cap {lit(2**31-1,32)})',
                    f'({"bvult" if need_alloc else "bvuge"} dst_cap {selected.term()})'])
    m.store(IN,constant(ID));m.store(IN+8,constant(top,32));m.store(IN+12,capacity)
    m.store(IN+16,constant(0,32));m.store(IN+20,constant(4 if constant_time else 0,32))
    m.store(SCR,constant(WD));m.store(SCR+12,dcap)
    vals=[m.fresh(f'word{i}') for i in range(top)];storewords(m,ID,vals)
    m.writable=[(SP-48,SP),(SCR+8,SCR+12),(SCR+16,SCR+20)];calls=[];goals=[]
    def hook(mm,pc):
        if pc==pcs['bn_expand2']:
            require(ptrs(m,['x0'])==[SCR] and not calls,'copy allocator')
            goals.append(same(m.read('w1'),selected));callee(m,constant(SCR));calls.append('expand')
        elif pc==pcs['memcpy']:
            require(ptrs(m,['x0','x1'])==[WD,ID],'copy addresses')
            size=m.read('x2');goals.extend([same(size,m.op('lsl',m.crop(selected,64),constant(3))),
                                            f'(bvuge {size.term()} {lit(8*top,64)})'])
            # The exact memcpy contract covers its entire count. Only live
            # source words are needed later; capacity-sized padding is opaque.
            storewords(m,WD,ldwords(m,ID,top));callee(m,constant(WD));calls.append('bytes')
        else:raise ValueError('unidentified copy contract')
        return True
    m.run(pcs['BN_copy'],EXIT,hook);abi(m)
    require(m.addr(m.read('x0'))==SCR and m.load(SCR+8,32)==constant(top,32) and m.load(SCR+16,32)==constant(0,32) and
            ldwords(m,WD,top)==vals and calls==(['expand'] if need_alloc else [])+(['bytes'] if top else []),'copied reduction source')
    solve(solver,'QF_BV',m.decls+m.defs,m.facts,conjunction(goals+m.guards))
    return True
