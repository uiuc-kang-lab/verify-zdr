"""Run decoded instructions around the private range and Montgomery field cuts."""
from dispatch import GROUP_METHOD,P
from encode import EncodeMachine
from layout import SP,initialize,callee,require
from machine import constant
from words import EXIT

G,PT,CTX,MOD,MONT,L,T,X,Y,Z=[0x210000+0x1000*i for i in range(10)]
WNAF='ossl_ec_wNAF_mul'
DISPATCH='ossl_ec_point_blind_coordinates'
BLIND='ossl_ec_GFp_simple_blind_coordinates'
FIELD='ossl_ec_GFp_mont_field_'
SLOTS={408:BLIND,280:FIELD+'encode',248:FIELD+'mul',256:FIELD+'sqr'}
NAMES=(WNAF,DISPATCH,*SLOTS.values(),'BN_to_montgomery','BN_mod_mul_montgomery','bnrand_range','bnrand',
       'BN_priv_rand_range_ex','BN_cmp','BN_num_bits','BN_is_bit_set','BN_is_zero',
       'BN_CTX_start','BN_CTX_end','BN_CTX_get','ERR_set_mark','ERR_pop_to_mark','ERR_new','ERR_set_debug','ERR_set_error')
START,RETURN,RETRY=0x3c998c,0x3c999c,0x3d4dec
PROGRAM=[('mul','z','l'),('mul','l','l'),('mul','x','v1'),('mul','v1','l'),('mul','y','v3')]
OUT=['v2','v4','v0']


class Run(EncodeMachine):
    def args(self,n):
        return [self.addr(self.read(f'x{i}')) for i in range(n)]

    def step(self,pc,hook):
        op,s=self.code[pc]
        if op=='cneg':
            d,v,c=s.split(', ');x=self.read(v)
            self.put(d,self.choose(self.cond(c),self.op('sub',constant(0,x.size),x),x))
            self.touched.add(pc);return pc+4
        if op in ('adrp','movk'):
            args=s.split(', ');val=int(args[1][1:],0)
            if op=='movk':
                shift=int(args[2].split('#')[1],0) if len(args)>2 else 0
                val=(self.addr(self.read(args[0]))&~(65535<<shift))|(val<<shift)
            self.set(args[0],val);self.touched.add(pc);return pc+4
        if op in ('br','blr'):
            self.touched.add(pc)
            dest=self.addr(self.read(s))
            if op=='blr':self.set('x30',pc+4)
            return dest
        return super().step(pc,hook)


def blind(code,pcs,table,scenario='done',flag=1,width=1):
    m=Run(code);initialize(m)
    m.set('x19',PT);m.set('x24',G)
    old_regs={i:m.read(f'x{i}') for i in range(19,30)}
    for p,val in [(SP+16,CTX),(G,GROUP_METHOD),(G+64,MOD),(G+120,MONT),(G+144,MONT+512),
                  (PT+16,X),(PT+24,Y),(PT+32,Z),*((GROUP_METHOD+k,v) for k,v in table.items())]:
        m.store(p,constant(val))
    m.store(PT+40,constant(flag,32))
    m.writable=[(SP-512,SP),(PT+40,PT+44)]
    env={X:'x',Y:'y',Z:'z'};steps=[];calls=[];draws=0;marks=0;scope=0;gets=0;snapshot=None
    def hook(_,dst):
        nonlocal scope,gets,draws,marks
        name=pcs.by_pc[dst]; ret=None
        if name=='BN_CTX_start':
            require(m.args(1)==[CTX] and scope==0,'start frame');scope=1
        elif name=='BN_CTX_get':
            require(m.args(1)==[CTX] and scope==1 and gets<2,'scratch frame');gets+=1
            ret=0 if gets==2 and scenario=='scratch' else [L,T][gets-1]
        elif name=='BN_CTX_end':
            require(m.args(1)==[CTX] and scope==1,'end frame');scope=0
        elif name.startswith('ERR_'):
            if name=='ERR_set_mark':require(marks==0,'nested mark');marks=1
            if name=='ERR_pop_to_mark':require(marks==1,'missing mark');marks=0
        elif name=='BN_priv_rand_range_ex':
            require(m.args(4)==[L,MOD,0,CTX] and marks==1 and scope==1,'wrong range/destination/mode')
            draws+=1
            top=0 if scenario=='repeat' and draws==1 else width
            m.store(L+8,constant(top,32));ret=int(scenario!='rng')
        elif name in ('BN_to_montgomery','BN_mod_mul_montgomery'):
            fail=scenario==f'field-{len(calls)}';calls.append(name)
            if name=='BN_to_montgomery':
                require(m.args(4)==[L,L,MONT,CTX] and draws and m.load(L+8,32).value>0,'lambda conversion')
                if not fail:env[L]='l'
            else:
                out,a,b,domain,c=m.args(5)
                require((domain,c)==(MONT,CTX) and a in env and b in env and out in (X,Y,Z,T),'field ABI')
                if fail:env.pop(out,None)
                else:
                    steps.append(('mul',env[a],env[b]));env[out]=f'v{len(steps)-1}'
            ret=int(not fail)
        else:return False
        callee(m,None if ret is None else constant(ret));return True
    pc=START
    for _ in range(1200):
        if pc==RETURN:break
        if pc==RETRY:
            # This loop invariant omits W21 (replaced by fresh status), X30
            # (overwritten by the first BL), flags and caller-saved registers.
            frame=(tuple(m.read(r) for r in ['sp','x19','x20','x22','x23','x24','x29']),
                   tuple(m.mem.get(a) for a in range(SP-64,SP,4)),
                   tuple(sorted(env.items())),m.load(PT+40,32),scope,marks,gets)
            if snapshot is None:snapshot=frame
            else:require(frame==snapshot,'zero retry changed live state')
        if pc in (pcs['BN_to_montgomery'],pcs['BN_mod_mul_montgomery']):
            back=m.addr(m.read('x30'));require(hook(m,pc),'unhandled field entry');pc=back
        else:pc=m.step(pc,hook)
    else:raise ValueError('unexpected blinding control')
    require(not m.guards and scope==marks==0 and gets==2 and m.read('sp').value==SP
            and all(m.read(f'x{i}')==v for i,v in old_regs.items()),'ABI, frame, or unresolved branch')
    rc=m.args(1)[0]
    require(rc==int(scenario!='scratch'),'incorrect returned status')
    require(m.step(RETURN,hook)==(RETURN+4 if rc else 0x3c9a54),'wrong wNAF continuation')
    result=[env.get(k,'unspecified') for k in [X,Y,Z]]
    flag_out=m.load(PT+40,32).value
    if scenario in ('done','repeat'):
        require(steps==PROGRAM and result==OUT and flag_out==0,'unexpected coordinate trace or flag')
        require(draws==1+int(scenario=='repeat') and len(calls)==6,'incomplete blinding')
    elif scenario in ('rng','scratch'):
        require(not calls and not steps and result==['x','y','z'] and flag_out==flag and
                draws==int(scenario=='rng'),'unexpected coordinate write')
    else:
        require(draws==1 and len(calls)==1+int(scenario.split('-')[1]) and flag_out==flag,'unexpected cleanup branch')
    return dict(status=rc,field_calls=calls,operations=steps,coordinates=result,flag=flag_out,draws=draws)


def sampler(code,pcs,rejections,last,upper_sign_result=1):
    """All positions and both compare signs; bnrand/BN_cmp are named contracts."""
    m=Run(code);initialize(m)
    for i,v in enumerate((L,MOD,0,CTX)):m.set(f'x{i}',v)
    m.store(MOD+8,constant(6,32));m.store(MOD+16,constant(0,32));m.store(MOD,constant(0x310000))
    for i in range(6):m.store(0x310000+8*i,constant(P>>(64*i)))
    m.writable=[(SP-256,SP)]
    draws=0;compares=0
    def hook(_,dst):
        nonlocal draws,compares
        name=pcs.by_pc[dst]
        if name=='BN_num_bits':
            require(m.args(1)==[MOD],'wrong bit length');v=P.bit_length()
        elif name=='BN_is_bit_set':
            require(m.args(2)==[MOD,382],'wrong modulus bit');return False
        elif name=='bnrand':
            require(m.args(7)==[2,L,384,2**32-1,0,0,CTX],'wrong private draw');draws+=1
            v=int(not(last=='rng-fail' and draws==rejections+1))
        elif name=='BN_cmp':
            require(m.args(2)==[L,MOD] and compares+1==draws,'wrong range check')
            compares+=1;v=upper_sign_result if compares<=rejections else -1
        elif name in ('ERR_new','ERR_set_debug','ERR_set_error'):v=0
        else:return False
        callee(m,constant(v));return True
    pc=pcs['BN_priv_rand_range_ex']
    for _ in range(4000):
        if pc==EXIT:break
        pc=m.step(pc,hook)
    else:raise ValueError('unbounded range invocation')
    from layout import abi
    abi(m)
    require(not m.guards and draws==rejections+1 and m.args(1)[0]==int(last=='accept')
            and compares==rejections+int(last=='accept'),'wrong sampler classification')
