"""Execute the linked inverse wrapper, its fixed exponent construction and Montgomery dispatch."""
from pathlib import Path
import struct
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'client-p384-import'))
from machine import Machine, Ptr, Terms, disassemble, signed

INV = 'ossl_ec_group_do_inverse_ord'
EXP = 'bn_mod_exp_mont_fixed_top'
INNER = ('BN_set_word', 'BN_sub', 'BN_ucmp', 'BN_usub', 'bn_sub_words', 'BN_is_odd')
EXTERNAL = ('BN_CTX_start', 'BN_CTX_end', 'BN_CTX_get', 'BN_CTX_free', 'bn_expand2', 'bn_wexpand')
NAMES = (INV, EXP, *INNER, *EXTERNAL)
MASK = (1 << 64) - 1


def require(ok, why):
    if not ok:
        raise ValueError(why)


class Run(Machine):
    def __init__(self, ops, src, order, override, failure, fresh, flag):
        self.ops, self.src, self.order, self.failure = ops, src, order, failure
        self.names = {start: name for name, (start, _) in src.items()}
        self.s = Terms()
        self.r = {f'x{i}': f'saved{i}' for i in range(31)}
        self.r.update(sp=Ptr('stack',512), x0=Ptr('group'), x1=Ptr('dst'), x2=Ptr('s'), x3=Ptr('ctx'))
        self.mem, self.calls, self.visited = {}, [], set()
        self.scope, self.window, self.output = 0, None, None
        self.mem.update({('group',0,8):Ptr('method'), ('method',400,8):override,
                         ('group',16,8):Ptr('order'), ('group',144,8):0 if failure=='mont' else Ptr('mont'),
                         ('s',16,4):0, ('order',0,8):Ptr('order-limbs'), ('order',8,4):6,
                         ('order',16,4):0, ('order',20,1):flag, ('e',0,8):0 if fresh else Ptr('e-limbs'),
                         ('e',12,4):0 if fresh else 6})
        for i in range(6):
            self.mem['order-limbs',i*8,8] = order >> (64*i) & MASK
        self.flags = None

    def memory(self, p, n, value=None):
        require(isinstance(p,Ptr), 'pointer outside regions')
        key=(p.region,p.offset,n)
        if value is None:
            if (p.region,n)==('order-limbs',4):return self.mem[p.region,p.offset,8] & 0xffffffff
            require(key in self.mem, 'unexpected read '+str(key))
            return self.mem[key]
        require((p.region=='stack' and 0<=p.offset<=512-n and p.offset%n==0)
                or (p.region=='e' and (p.offset,n) in ((8,4),(16,4)))
                or (p.region=='e-limbs' and n==8 and p.offset%8==0 and 0<=p.offset<48),
                'unexpected write '+str(key))
        self.mem[key]=value

    def cond(self, cc):
        a,b,w=self.flags
        if cc=='hs':return not self.s.test('lo',a,b,w)
        if cc=='le':return not self.s.test('gt',a,b,w)
        if cc=='mi':return bool(((a-b)>>(w-1))&1)
        return super().cond(cc)

    def branch(self,p,pc):
        require(isinstance(p,bool),'unspecified branch')
        return p

    def step(self,pc):
        op,args=self.ops[pc]
        if op=='ldrsw':
            self.set(args[0],signed(self.memory(self.addr(args[1],[]),4),32)&MASK)
        elif op=='adds':
            reg,a,b=args
            width=32 if reg.startswith('w') else 64
            a,b=self.get(a),self.get(b)
            # Only carry-clear is consumed after this positive increment.
            require(self.ops[pc+8][0]=='b.lo' and b==1,'unexpected addition flag consumer')
            self.flags=(a,(1<<width)-b,width)
            self.set(reg,(a+b)&((1<<width)-1))
        elif op=='cmp' and len(args)==3 and args[2]=='lsl #12':
            self.flags=(self.get(args[0]),self.get(args[1])<<12,32)
        else:
            return super().step(pc)
        return pc+4

    def execute(self, name, stop=None):
        pc=self.src[name][0]
        frame={r:self.get(r) for r in ['sp',*(f'x{i}' for i in range(19,31))]}
        for _ in range(600):
            if pc==stop:return
            self.visited.add(pc)
            pc=self.step(pc)
            if pc is None:
                require(stop is None,'short return before arithmetic cut')
                require(all(self.get(r)==v for r,v in frame.items()),'callee frame changed in '+name)
                return
        raise ValueError('unexpected loop')

    def call(self,target):
        name=self.names[target]
        self.calls.append(name)
        a=[self.get(f'x{i}') for i in range(6)]
        p=lambda name:Ptr(name)
        def expect(*xs):require(a[:len(xs)]==list(xs),'wrong operands for '+name)
        if name in INNER and not (name=='BN_ucmp' and a[0]==p('s')):
            self.execute(name)
            return
        if name=='BN_ucmp':
            expect(p('s'),p('order'))
            result=0xffffffff  # sign of unsigned magnitude comparison, given 0 < s < n
        elif name=='BN_CTX_start':
            expect(p('ctx'));self.scope+=1;result=None
        elif name=='BN_CTX_get':
            expect(p('ctx'));require(self.scope==1,'ctx get scope')
            result=0 if self.failure=='get' else p('e')
        elif name=='BN_CTX_end':
            expect(p('ctx'));require(self.scope==1,'ctx end scope')
            self.scope=0;result=None
        elif name=='BN_CTX_free':
            expect(0);result=None
        elif name in ('bn_expand2','bn_wexpand'):
            size=1 if name=='bn_expand2' else 6
            expect(p('e'),size)
            result=0 if self.failure==name else p('e')
            if result:
                self.mem['e',0,8]=p('e-limbs')
                self.mem['e',12,4]=max(size,self.mem['e',12,4])
        elif name==EXP:
            expect(p('dst'),p('s'),p('e'),p('order'),p('ctx'),p('mont'))
            require(self.scope==1 and self.mem['e',8,4]==6 and self.mem['e',16,4]==0,'exponent descriptor')
            exponent=sum(self.mem['e-limbs',i*8,8]<<(64*i) for i in range(6))
            require(exponent==self.order-2,'exponent limbs')
            # Execute the prefix of the original exponentiator through window selection.
            saved=self.r.copy()
            self.execute(name,0x3a4b78)
            self.window=self.get('w24')
            require((self.window,self.scope)==(5,2),'exponentiation path')
            require([self.get(reg) for reg in ('x23','x28','x25','x22','x19','x21')]==a,
                    'fixed-window operands')
            # Contract on return from the entire exponentiator. Nested context is closed.
            self.r=saved
            self.scope-=1
            result=0 if self.failure==EXP else 1
            if result:self.output=(p('dst'),'powmod',p('s'),exponent,self.order)
        else:
            raise ValueError('unmodelled call '+name)
        for i in range(19): self.r[f'x{i}']=f'clobber_{name}_{i}'
        self.r['x30']='helper link scratch'
        self.flags=None
        if result is not None:self.set('x0',result)

    def verify(self):
        self.execute(INV)
        expected=self.failure is None
        require((self.get('w0'),self.scope)==(int(expected),0),'inverse status/scope')
        require(self.get('sp')==Ptr('stack',512) and all(self.get(f'x{i}')==f'saved{i}' for i in range(19,31)),
                'unbalanced inverse return')
        require((self.output is not None)==expected,'write without exponentiation success')
        require(self.calls.count(EXP)==int(self.failure in (None,EXP)),'incorrect exponentiation schedule')
        require(self.calls.count('BN_CTX_free')==int(self.failure!='mont'),'cleanup schedule')


def run(src,n,override):
    ops={}
    for name in (INV,EXP,*INNER):
        ops.update(disassemble(*src[name]))
    cases=0;visited=set()
    for fresh in (True,False):
        for flag in (0,4):
            for failure in (None,'mont','get','bn_wexpand',EXP,*(['bn_expand2'] if fresh else [])):
                vm=Run(ops,src,n,override,failure,fresh,flag)
                vm.verify();visited.update(vm.visited);cases+=1
    return {'executions':cases,'distinct_instructions':len(visited),'window_bits':5}


def controls(src,n,override):
    changes = [
        ('form_n_minus_one',INV,0x3c7bac,0x52800021),
        ('use_order_as_base',INV,0x3c7bdc,0xaa0303e1),
        ('reverse_exponentiation_status',INV,0x3c7bf0,0x1a9f17f5),
        ('omit_low_limb_subtraction','bn_sub_words',0x3a1270,0xeb1f010a),
        ('choose_four_bit_window',EXP,0x3a4b58,0x52800098),
        ('initialize_mont_from_wrong_field',PRECOMPUTE,0x3c6c30,0xf9404a81),
    ]
    outcome={}
    for label,name,pc,word in changes:
        start,code=src[name];changed=bytearray(code)
        struct.pack_into('<I',changed,pc-start,word)
        variant={**src,name:(start,bytes(changed))}
        try:
            if name==PRECOMPUTE:setup(variant)
            else:run(variant,n,override)
        except ValueError as error:outcome[label]=str(error)
        else:raise ValueError('mutation survived: '+label)
    return outcome


PRECOMPUTE='ec_precompute_mont_data'
SETUP=(PRECOMPUTE,'BN_CTX_new_ex','BN_MONT_CTX_free','BN_MONT_CTX_new','BN_MONT_CTX_set')


class Precompute(Run):
    """Fill the original group's order-specific Montgomery slot before the key copies it."""
    def __init__(self,ops,src,failure,previous):
        super().__init__(ops,src,0,0,failure,True,0)
        self.previous=previous
        self.mem['group',144,8]=previous
        self.mem['group',168,8]=Ptr('libctx')
        self.initialized=False

    def memory(self,p,n,value=None):
        if value is not None and (p,n)==(Ptr('group',144),8):
            self.mem['group',144,8]=value
            return
        return super().memory(p,n,value)

    def call(self,target):
        name=self.names[target]
        a=[self.get(f'x{i}') for i in range(3)]
        if name=='BN_CTX_new_ex':
            require(a[0]==Ptr('libctx'),'setup libctx')
            result=0 if self.failure=='ctx' else Ptr('ctx')
        elif name=='BN_MONT_CTX_free':
            expected=Ptr('mont') if self.initialized else self.previous
            require(a[0]==expected,'free wrong Montgomery context')
            result=None
        elif name=='BN_MONT_CTX_new':
            result=0 if self.failure=='new' else Ptr('mont')
        elif name=='BN_MONT_CTX_set':
            require(a==[Ptr('mont'),Ptr('order'),Ptr('ctx')] and self.mem['group',144,8]==Ptr('mont'),
                    'wrong context modulus or destination')
            self.initialized=True
            result=int(self.failure!='set')
        elif name=='BN_CTX_free':
            require(a[0]==(0 if self.failure=='ctx' else Ptr('ctx')),'setup cleanup')
            result=None
        else:
            raise ValueError('unexpected setup helper')
        for i in range(19):self.r[f'x{i}']=f'clobber_{name}_{i}'
        self.r['x30']='helper link scratch'
        self.flags=None
        if result is not None:self.set('x0',result)

    def verify_setup(self):
        self.execute(PRECOMPUTE)
        success=self.failure is None
        require(self.get('w0')==int(success) and self.mem['group',144,8]==(Ptr('mont') if success else 0),
                'invalid setup return')
        require(not success or self.initialized,'setup failed to initialize context')
        require(self.get('sp')==Ptr('stack',512) and all(self.get(f'x{i}')==f'saved{i}' for i in range(19,31)),
                'unbalanced setup return')


def setup(src):
    ops=disassemble(*src[PRECOMPUTE]);visited=set()
    for previous in (0,Ptr('old-context')):
        for failure in [None,'ctx','new','set']:
            vm=Precompute(ops,src,failure,previous)
            vm.verify_setup()
            visited.update(vm.visited)
    return len(visited)
