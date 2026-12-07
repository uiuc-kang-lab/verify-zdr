"""Object identity, width, exact-product and reducer handoff on the native short route."""
from encode import EncodeMachine
from machine import Value,constant
from layout import initialize,abi,callee,require,aggregate,SP
from words import EXIT,BASE,solve

OUT,A,B,MONT,CTX,TMP,EXTRA,GROUP=[0x200000+i*4096 for i in range(8)]
BUF={k:0x300000+i*256 for i,k in enumerate((OUT,A,B,TMP,EXTRA,MONT))}
MUL='bn_mul_mont_fixed_top'
PUBLIC='BN_mod_mul_montgomery'
FIELD='ossl_ec_GFp_mont_field_mul'
SQUARE='ossl_ec_GFp_mont_field_sqr'
R=BASE**6


def ordinary(solver,code,pcs,wa,wb):
    # Instantiate the predecessor's row contracts at this arbitrary-factor entry.
    # The full product starts in distinct fresh, writable scratch.
    m=EncodeMachine(code);initialize(m)
    for reg,v in enumerate((BUF[TMP],BUF[A],wa,BUF[B],wb)):m.set(f'x{reg}',v)
    for ptr,w,name in ((A,wa,'a'),(B,wb,'b')):
        for i in range(w):m.store(BUF[ptr]+8*i,Value(11+i,64,f'{name}{i}'))
    m.writable=[(SP-300,SP),(BUF[TMP],BUF[TMP]+8*(wa+wb))]
    lo,hi=min(wa,wb),max(wa,wb)
    longer,shorter=(A,B) if wa>=wb else (B,A)
    decls=[];facts=[];rows=[]
    def hook(_,pc):
        name=pcs.by_pc[pc]
        if name not in ('bn_mul_words','bn_mul_add_words'):return False
        j=len(rows)
        require(j<lo and (name=='bn_mul_words')==(j==0),'word row identity')
        out,src,n=[m.addr(m.read(f'x{i}')) for i in range(3)]
        require((out,src,n)==(BUF[TMP]+8*j,BUF[longer],hi),'word row addresses')
        require(m.read('x3')==m.load(BUF[shorter]+8*j,64),'word factor differs')
        require(all(m.load(src+8*i,64).symbol==('a' if longer==A else 'b')+str(i) for i in range(hi)),
                'longer factor changed')
        pname=f'p{j}';decls.append(f'(declare-const {pname} Int)')
        previous=aggregate([m.load(out+8*i,64).symbol for i in range(hi)]) if j else '0'
        words=[]
        for i in range(hi+1):
            tag=f'w{j}_{i}';words.append(tag);v=Value(11+i,64,tag)
            decls.append(f'(declare-const {tag} Int)')
            if i<hi:m.store(out+8*i,v)
            else:carry=v
        facts.append(f'(= {aggregate(words)} (+ {pname} {previous}))')
        rows.append(pname);callee(m,carry);return True
    m.run(pcs['bn_mul_normal'],EXIT,hook);abi(m)
    require(len(rows)==lo and not m.guards,'ordinary row count/control')
    actual=aggregate([m.load(BUF[TMP]+8*i,64).symbol for i in range(wa+wb)])
    solve(solver,'QF_LIA',decls,facts,f'(= {actual} {aggregate(rows)})')
    # Replace each proven exact word-row by its original operands. No bound
    # on the old ordinary product or any modular truncation enters this step.
    left=aggregate([f'a{i}' for i in range(wa)])
    right=aggregate([f'b{i}' for i in range(wb)])
    many,small=(left,'b') if longer==A else (right,'a')
    symbolic=aggregate([f'(* {many} {small}{i})' for i in range(lo)])
    digits=[f'(declare-const {s}{i} Int)' for s,w in [('a',wa),('b',wb)] for i in range(w)]
    solve(solver,'QF_NIA',digits,[],f'(= {symbolic} (* {left} {right}))')
    return len(m.touched)


def route(code,pcs,modulus,wa,wb,mode,entry,fail=None,move_scratch=False,move_result=False):
    same=mode in ('square','square-in-place')
    require(not same or wa==wb,'same object width mismatch')
    require(entry!=SQUARE or same,'field square requires one factor')
    rhs=A if same else B
    dest={'disjoint':OUT,'left':A,'right':B,'square':OUT,'square-in-place':A}[mode]
    m=EncodeMachine(code);initialize(m)
    for ptr,w in [(OUT,0),(A,wa),(B,wb),(TMP,0),(EXTRA,0)]:
        m.store(ptr,constant(BUF[ptr]));m.store(ptr+8,constant(w,32))
        m.store(ptr+12,constant(w,32));m.store(ptr+16,constant(0,32))
        if ptr in (A,B):
            for i in range(w):m.store(BUF[ptr]+8*i,Value(21+i,64,f'{"a" if ptr==A else "b"}{i}'))
    m.store(GROUP+120,constant(MONT));m.store(MONT+24,constant(BUF[MONT]));m.store(MONT+32,constant(6,32))
    m.store(MONT+40,constant(0,32));m.store(MONT+72,constant((-pow(modulus,-1,BASE))%BASE))
    for i in range(6):m.store(BUF[MONT]+8*i,constant(modulus>>(64*i)))
    if entry==SQUARE:inputs=(GROUP,dest,A,CTX)
    elif entry==FIELD:inputs=(GROUP,dest,A,rhs,CTX)
    else:inputs=(dest,A,rhs,MONT,CTX)
    for i,v in enumerate(inputs):m.set(f'x{i}',v)
    fresh_product=0x320000;fresh_result=0x330000
    m.writable=[(SP-1536,SP),(dest,dest+24),(BUF[dest],BUF[dest]+48),(TMP,TMP+24),(BUF[TMP],BUF[TMP]+96),
                (fresh_product,fresh_product+96),(fresh_result,fresh_result+48)]
    def data(obj):return m.addr(m.load(obj,64))
    events=[];state={'scope':0,'computed':False,'reduced':False,'normalized':False}
    top=wa+wb if wa and wb else 0
    args=lambda k:[m.addr(m.read(f'x{i}')) for i in range(k)]
    def inputs_unchanged():
        for obj,w,prefix in ((A,wa,'a'),(rhs,wb,'a' if same else 'b')):
            require(m.load(obj+8,32).value==w and m.load(obj+16,32).value==0 and
                    all(m.load(BUF[obj]+8*i,64).symbol==f'{prefix}{i}' for i in range(w)),'source changed before reduction')
    def hook(_,pc):
        name=pcs.by_pc[pc];ret=None
        if name=='BN_CTX_start':
            require(args(1)==[CTX],'wrong context start');state['scope']+=1
        elif name=='BN_CTX_end':
            require(args(1)==[CTX] and state['scope']>0,'wrong context end');state['scope']-=1
        elif name=='BN_CTX_get':
            depth=state['scope'];require(args(1)==[CTX] and depth in (1,2),'wrong temporary scope')
            ret=constant(0 if fail=='temp' or fail=='square_temp' and depth==2 else TMP if depth==1 else EXTRA)
        elif name=='bn_wexpand':
            require(args(2)==[TMP,top],'unbounded or aliased product allocation')
            if fail!='grow':
                m.store(TMP+12,constant(top,32))
                if move_scratch:m.store(TMP,constant(fresh_product))
            ret=constant(0 if fail=='grow' else TMP)
        elif name in ('bn_mul_normal','bn_sqr_normal','bn_sqr_comba4'):
            inputs_unchanged()
            if not same:
                require(name=='bn_mul_normal' and args(5)==[data(TMP),BUF[A],wa,BUF[B],wb],'unequal object product cut')
            elif wa==4:
                require(name=='bn_sqr_comba4' and args(2)==[data(TMP),BUF[A]],'Comba arguments')
            else:
                require(name=='bn_sqr_normal' and args(4)==[data(TMP),BUF[A],wa,m.read('sp').value]
                        and SP-1536<=m.read('sp').value<=SP-16*wa,'ordinary square arguments')
            require(state['scope']==2 and not state['computed'],'wrong product lifetime')
            # These are the exact 2w / wa+wb words proven by square() / ordinary().
            for i in range(top):m.store(data(TMP)+8*i,Value(i+5,64,f'product{i}'))
            state['computed']=True
        elif name=='bn_from_montgomery_word':
            inputs_unchanged()
            require(args(3)==[dest,TMP,MONT] and dest!=TMP and state['scope']==1 and not state['reduced'],
                    'word reducer ABI')
            require(data(TMP)==(fresh_product if move_scratch and top else BUF[TMP]) and data(dest)==BUF[dest] and
                    data(TMP)!=data(dest) and
                    m.load(TMP+8,32).value==top and m.load(TMP+12,32).value>=top and m.load(TMP+16,32).value==0,
                    'full scratch top, capacity or sign')
            require(state['computed']==bool(top) and all(m.load(data(TMP)+8*i,64).symbol==f'product{i}' for i in range(top)),
                    'reducer did not consume all computed words')
            require(m.load(MONT+32,32).value==6 and m.load(MONT+40,32).value==0 and
                    (m.load(MONT+72,64).value*modulus)%BASE==BASE-1,'order/field context shape')
            state['reduced']=True
            if fail!='reduce':
                if m.load(dest+12,32).value<6:
                    if move_result:m.store(dest,constant(fresh_result))
                    m.store(dest+12,constant(6,32))
                for i in range(6):m.store(data(dest)+8*i,Value(i+3,64,f'z{i}'))
                m.store(dest+8,constant(6,32));m.store(dest+16,constant(0,32))
            ret=constant(0 if fail=='reduce' else 1)
        elif name=='bn_correct_top':
            require(args(1)==[dest] and state['reduced'] and m.load(dest+8,32).value==6 and
                    m.load(dest+16,32).value==0 and m.load(dest+12,32).value>=6 and
                    all(m.load(data(dest)+8*i,64).symbol==f'z{i}' for i in range(6)),'normalization target or input fields')
            m.store(dest+8,Value(6,32,'normalized'));state['normalized']=True
        else:return False
        events.append(name);callee(m,ret);return True
    m.run(pcs[entry],EXIT,hook);abi(m)
    require(not m.guards and state['scope']==0 and m.read('w0').value==int(fail is None),'status, branch or scope')
    if fail:require(state['reduced']==(fail=='reduce'),'failed calculation reached reduction')
    else:
        require(state['reduced'] and state['normalized']==(entry!=MUL) and m.load(dest+16,32).value==0 and
                m.load(dest+12,32).value>=6 and all(m.load(data(dest)+8*i,64).symbol==f'z{i}' for i in range(6)),'destination result')
        require(m.load(dest+8,32)==(constant(6,32) if entry==MUL else Value(6,32,'normalized')),'returned top')
    return m.touched,events
