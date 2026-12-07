"""Extract the decoded-coordinate polynomial computed by the pinned ARM64 point doubler."""
from sympy import expand, symbols
from triton import MemoryAccess
from mulpath import GROUP, Q, OUT, CTX, STACK, RETURN
from width import Counterexample

EXEC=('EC_POINT_dbl','ossl_ec_GFp_simple_dbl','EC_POINT_is_at_infinity','ossl_ec_GFp_simple_is_at_infinity',
      'BN_is_zero','BN_zero_ex','ossl_ec_GFp_mont_field_sqr','ossl_ec_GFp_mont_field_mul')
LEAVES=('BN_CTX_start','BN_CTX_get','BN_CTX_end','BN_CTX_free','BN_copy','BN_mod_mul_montgomery',
        'BN_mod_lshift1_quick','BN_mod_lshift_quick','BN_mod_add_quick','BN_mod_sub_quick')
SLOTS={168:'ossl_ec_GFp_simple_dbl',184:'ossl_ec_GFp_simple_is_at_infinity',
       248:'ossl_ec_GFp_mont_field_mul',256:'ossl_ec_GFp_mont_field_sqr'}
FIELD,MONT,A=0x5100000,0x5100100,0x5100200
X,Y,Z=symbols('x y z')
T=[0x5400000+256*i for i in range(4)]


def replay(code,sym,method,table,layout,zc,*,zero_y=False,fail=None):
    # Start at the public entry and run the selected native method until RET.
    # Abstract BIGNUM writes track decoded Montgomery field elements.
    from binding import Calls
    class Native(Calls):
        def check(self,*goals):
            for g in goals:
                if g.isSymbolized():super().check(g)
                elif not g.evaluate():raise Counterexample('incorrect native argument or result')
        def pointer(self,i):
            a=self.reg(f'x{i}');self.check(a==a.evaluate());return a.evaluate()
    m=Native(code);dst=Q if layout=='in_place' else OUT
    m.t.setConcreteMemoryAreaValue(method,table)
    m.mem(GROUP,8,method);m.mem(GROUP+32,4,715);m.mem(GROUP+64,8,FIELD)
    m.mem(GROUP+96,8,A);m.mem(GROUP+112,4,1);m.mem(GROUP+120,8,MONT)
    loc=lambda p,j:p+192+32*j
    for p in set((dst,Q)):
        m.mem(p,8,method);m.mem(p+8,4,715)
        for j in range(3):m.mem(p+16+8*j,8,loc(p,j))
    top=m.mem(loc(Q,2)+8,4,0 if zc=='infinity' else 6,'input_z_top')
    one=m.mem(Q+40,4,int(zc=='unit'),'unit_hint')
    m.domain.append(top==0 if zc=='infinity' else top!=0)
    if zc!='infinity':m.domain.append(one!=0 if zc=='unit' else one==0)
    z=1 if zc=='unit' else Z
    y=0 if zero_y else Y
    values={A:-3,loc(Q,0):X,loc(Q,1):y,loc(Q,2):z}
    names={A:'a',loc(Q,0):'x',loc(Q,1):'y',loc(Q,2):'z'}
    program=[]
    if dst!=Q:
        for j,a in enumerate(symbols('old_x old_y old_z')):values[loc(dst,j)]=a
    for i,val in enumerate((GROUP,dst,Q,CTX)):m.reg(f'x{i}',val)
    m.reg('x30',RETURN);m.reg('sp',STACK)
    originals={i:m.reg(f'x{i}',i*127+4096,True) for i in range(19,30)}
    m.start(sym['EC_POINT_dbl'][0])
    extern={sym[n][0]:n for n in LEAVES};arith=[];depth=0;alloc=0;failure_seen=False
    while (pc:=m.t.getConcreteRegisterValue(m.t.registers.pc))!=RETURN:
        if m.reg('pc').isSymbolized():m.check(m.reg('pc')==pc)
        if pc==sym['ossl_ec_GFp_simple_dbl'][0]:
            m.check(*(m.reg(f'x{i}')==v for i,v in enumerate((GROUP,dst,Q,CTX))))
        if pc in extern:
            name=extern[pc];ret=m.pointer(30)
            if name=='BN_CTX_start':
                m.check(m.reg('x0')==CTX);depth+=1;answer=0
            elif name=='BN_CTX_end':
                m.check(m.reg('x0')==CTX);depth-=1;answer=0
            elif name=='BN_CTX_free':
                m.check(m.reg('x0')==0);answer=0
            elif name=='BN_CTX_get':
                m.check(m.reg('x0')==CTX)
                answer=T[alloc] if fail!='temp' or alloc<3 else 0;alloc+=1
                if not answer:failure_seen=True
            else:
                out=m.pointer(0);base=m.pointer(1);first=values[base]
                if out not in (*T,*(loc(dst,i) for i in range(3))):
                    raise Counterexample('unexpected arithmetic destination')
                if name=='BN_copy':
                    expr=first;op=['copy',names[base]]
                elif name=='BN_mod_mul_montgomery':
                    m.check(m.reg('x3')==MONT,m.reg('x4')==CTX)
                    expr=first*values[m.pointer(2)];op=['mul',names[base],names[m.pointer(2)]]
                elif name in ('BN_mod_add_quick','BN_mod_sub_quick'):
                    m.check(m.reg('x3')==FIELD)
                    second=values[m.pointer(2)]
                    expr=first+second if name=='BN_mod_add_quick' else first-second
                    op=['add' if name=='BN_mod_add_quick' else 'sub',names[base],names[m.pointer(2)]]
                elif name=='BN_mod_lshift1_quick':
                    m.check(m.reg('x2')==FIELD);expr=first*2;op=['scale',2,names[base]]
                elif name=='BN_mod_lshift_quick':
                    m.check(m.reg('x3')==FIELD)
                    shift=m.pointer(2)
                    if shift not in (2,3):raise Counterexample('wrong modular shift count')
                    expr=first*(1<<shift);op=['scale',1<<shift,names[base]]
                else:raise ValueError(name)
                arith.append(f'{ret-4:#x} {name}')
                if fail==ret-4:
                    answer=0;failure_seen=True
                else:
                    answer=out if name=='BN_copy' else 1
                    values[out]=expand(expr)
                    names[out]='v'+str(len(program));program.append(op)
            m.skip(ret,answer)
        else:m.step(pc)
        if m.steps>310:raise ValueError('unexpected native point-doubling path')
    if depth or failure_seen!=(fail is not None):raise ValueError('unexpected cleanup/failure path')
    m.check(m.reg('x0')==int(fail is None),m.reg('sp')==STACK,
            *(m.reg(f'x{i}')==v for i,v in originals.items()))
    if alloc not in (0,4):raise ValueError('incorrect scratch count')
    if fail is None:
        m.check(m.t.getMemoryAst(MemoryAccess(dst+40,4))==0)
        if zc=='infinity':
            m.check(m.t.getMemoryAst(MemoryAccess(loc(dst,2)+8,4))==0,
                    m.t.getMemoryAst(MemoryAccess(loc(dst,2)+16,4))==0)
            if arith:raise Counterexample('arithmetic on infinity')
        else:
            tangent=3*X**2-3 if zc=='unit' else 3*(X+z**2)*(X-z**2)
            v=4*X*y**2
            xo=tangent**2-2*v
            expected=(xo,tangent*(v-xo)-8*y**4,2*y*z)
            if any(expand(values[loc(dst,j)]-value)!=0 for j,value in enumerate(expected)):
                raise Counterexample('native output differs from the Jacobian formula')
    result=dict(instructions=m.steps,operations=arith,temporaries=alloc)
    if fail is None and zc!='infinity' and not zero_y:
        result['decoded_field_program']=dict(operations=program,coordinates=[names[loc(dst,j)] for j in range(3)])
    return result
