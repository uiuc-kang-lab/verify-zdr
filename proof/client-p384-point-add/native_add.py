"""Symbolic Jacobian coordinate values attached to the actual ARM64 call operands."""
from itertools import product
from sympy import symbols, Integer, expand
from triton import MemoryAccess
from binding import Calls
from width import Counterexample

GROUP, LEFT, RIGHT, SEPARATE, FIELD, CTX = (0x4100000 + 4096*i for i in range(6))
TEMPS = [0x4200000+4096*i for i in range(7)]
STACK, RETURN = 0x5000000, 0x7000000
X,Y,Z,U,V,W = symbols("x1 y1 z1 x2 y2 z2")
EXEC = ("EC_POINT_add","ossl_ec_GFp_simple_add","EC_POINT_is_at_infinity",
        "ossl_ec_GFp_simple_is_at_infinity","EC_POINT_copy","ossl_ec_GFp_simple_point_copy",
        "BN_zero_ex","BN_is_zero","BN_is_odd","EC_POINT_dbl")
LEAVES = ("BN_CTX_start","BN_CTX_get","BN_CTX_end","BN_CTX_free","BN_copy",
          "BN_mod_add_quick","BN_mod_sub_quick","BN_mod_lshift1_quick","BN_add","BN_rshift1",
          "ossl_ec_GFp_mont_field_mul","ossl_ec_GFp_mont_field_sqr","ossl_ec_GFp_simple_dbl")
SLOTS = {104:"ossl_ec_GFp_simple_point_copy",160:"ossl_ec_GFp_simple_add",168:"ossl_ec_GFp_simple_dbl",
         184:"ossl_ec_GFp_simple_is_at_infinity",248:"ossl_ec_GFp_mont_field_mul",256:"ossl_ec_GFp_mont_field_sqr"}


def require(condition,message):
    if not condition:
        raise Counterexample(message)


def same(expr, expected, message):
    require(expand(expr-expected)==0,message)


def field_addresses(point):
    return tuple(point+0x100+0x50*i for i in range(3))


def cases():
    for a,b in product((False,True),repeat=2):
        for output in ("separate","left","right"):
            for relation in ("generic_even","generic_odd","generic_zero","equal","opposite"):
                yield relation,a,b,output
    for relation in ("left_infinity","right_infinity","both_infinity"):
        for flag in (False,True):
            for output in ("separate","left","right"):
                yield relation,flag,flag,output
    for relation in ("identical_object","identical_infinity"):
        for output in ("separate","left"):
            yield relation,False,False,output


class PointMachine(Calls):
    def __init__(self,code):
        super().__init__(code)
        self.defined=set()
        self.public_io=[]
    def mem(self,addr,size,value,name=None):
        self.defined.update(range(addr,addr+size))
        return super().mem(addr,size,value,name)
    def step(self,pc):
        nr,nw=len(self.reads),len(self.writes)
        super().step(pc)
        for address,n in self.reads[nr:]:
            a=address.evaluate()
            require(all(i in self.defined for i in range(a,a+n)),"read of unspecified memory")
            if address.isSymbolized():self.public_io.append(address==a)
        for address,n in self.writes[nw:]:
            a=address.evaluate()
            self.defined.update(range(a,a+n))

def run(code,sym,table,method,case):
    relation,unit1,unit2,which=case
    ident=relation.startswith("identical")
    right=LEFT if ident else RIGHT
    out={"separate":SEPARATE,"left":LEFT,"right":right}[which]
    inf1=relation in ("left_infinity","both_infinity","identical_infinity")
    inf2=relation in ("right_infinity","both_infinity","identical_infinity")
    z1=Integer(0 if inf1 else 1) if inf1 or unit1 else Z
    z2=Integer(0 if inf2 else 1) if inf2 or unit2 else W
    before={LEFT:(X,Y,z1),RIGHT:(U,V,z2),SEPARATE:symbols("oldx oldy oldz")}
    flags={LEFT:int(unit1 and not inf1),RIGHT:int(unit2 and not inf2),SEPARATE:1}
    m=PointMachine(code)
    m.t.setConcreteMemoryAreaValue(method,table)
    m.defined.update(range(method,method+len(table)))
    m.mem(GROUP,8,method);m.mem(GROUP+32,4,715);m.mem(GROUP+64,8,FIELD)
    field={}
    names={}
    operations=[]
    for pt,values in before.items():
        m.mem(pt,8,method);m.mem(pt+8,4,715);m.mem(pt+40,4,flags[pt])
        for i,(bn,expr) in enumerate(zip(field_addresses(pt),values,strict=True)):
            m.mem(pt+16+8*i,8,bn);field[bn]=expr
            names[bn]={LEFT:("x","y","z"),RIGHT:("u","v","w"),SEPARATE:("oldx","oldy","oldz")}[pt][i]
    def word(addr,n):return m.t.getMemoryAst(MemoryAccess(addr,n))
    goals=[]
    def check(node,reason):
        if not node.evaluate(): raise Counterexample(reason)
        if node.isSymbolized():goals.append(node)
    def pointer(i):
        node=m.reg(f"x{i}"); value=node.evaluate();check(node==value,"call argument")
        return value
    def args(*expected):
        require(tuple(pointer(i) for i in range(len(expected)))==expected,"helper ABI")
    h=X*z2**2-U*z1**2;d=Y*z2**3-V*z1**3
    numerator=(X*z2**2+U*z1**2)*h**2
    expected_x=d**2-numerator
    twice_y=d*(numerator-2*expected_x)-(Y*z2**3+V*z1**3)*h**3
    expected_z=z1*z2*h
    allowed_out=set(field_addresses(out))|set(TEMPS)
    def put(bn,value,operation=(),operands=()):
        require(bn in allowed_out,"helper mutated a source or unrelated BIGNUM")
        field[bn]=value
        if relation.startswith("generic"):
            require(isinstance(operation,str),"unlabelled generic operation")
            step=[operation,*(names[x] for x in operands)]
            names[bn]="v"+str(len(operations))
            operations.append(step)
    def top(bn,zero,label):
        t=m.mem(bn+8,4,0 if zero else 1,label)
        m.domain.append(t==0 if zero else m.a.land([t!=0,m.a.bvule(t,m.a.bv(6,32))]))
    for pt in (LEFT,RIGHT):
        top(field_addresses(pt)[2],before[pt][2]==0,"source_z_top_"+str(pt))
    # Actual BIGNUM and point field addresses are fixed disjoint representatives.
    # Stage only the successful non-null context branch used by the multiplier.
    for i,v in enumerate((GROUP,out,LEFT,right,CTX)):m.reg(f"x{i}",v)
    saved=[m.reg(f"x{i}",0x800000+i,True) for i in range(19,30)]
    m.reg("sp",STACK);m.reg("x30",RETURN)
    by_pc={sym[n][0]:n for n in LEAVES}
    gets=depth=maximum=0; dbl=None
    parity=None; lifted=False; pred=[]; calls=[]
    m.start(sym["EC_POINT_add"][0])
    while (pc:=m.reg("pc").evaluate())!=RETURN:
        require(m.steps<900,"point addition did not terminate")
        lr=m.reg("x30").evaluate()
        if pc==sym["BN_is_zero"][0] and lr in (0x3d39ec,0x3d39f8):
            bn=pointer(0)
            first=lr==0x3d39ec
            same(field[bn],h if first else d,"zero predicate selected wrong field difference")
            zero=relation in ("equal","opposite") if first else relation=="equal"
            top(bn,zero,"difference_top_"+str(lr));pred.append(("h" if first else "d",zero))
        if pc==sym["BN_is_odd"][0]:
            bn=pointer(0);same(field[bn],twice_y,"wrong numerator for halving")
            parity=relation=="generic_odd"
            top(bn,relation=="generic_zero","parity_top")
            limbs=0x4300000
            m.mem(bn,8,limbs)
            low=m.mem(limbs,4,int(parity),"low_limb")
            if relation!="generic_zero":m.domain.append((low & 1)==int(parity))
        if pc==sym["BN_zero_ex"][0]:
            args(field_addresses(out)[2]);put(pointer(0),Integer(0))
        if pc in by_pc:
            name=by_pc[pc];calls.append(name)
            check(m.reg("x30")==lr,"helper return")
            val=1
            if name=="BN_CTX_start":
                args(CTX);require(depth==0,"unexpected nested frame")
                depth=1;maximum=1
            elif name=="BN_CTX_get":
                args(CTX);require(depth==1 and gets<7,"scratch allocation")
                val=TEMPS[gets];gets+=1
            elif name=="BN_CTX_end":
                require(pointer(0)==(CTX if depth else 0),"ending other context")
                depth=0
            elif name=="BN_CTX_free":args(0)
            elif name=="ossl_ec_GFp_simple_dbl":
                args(GROUP,out,LEFT,CTX)
                require(ident or relation=="equal","unjustified doubling")
                require(depth==0,"live scratch at doubling")
                dbl=m.mem(0x4500000,4,1,"doubling_result")
                m.domain.append(m.a.lor([dbl==0,dbl==1]))
                val=m.a.zx(32,dbl)
            elif name=="BN_copy":
                dst,src=pointer(0),pointer(1)
                put(dst,field[src],"copy",(src,));val=dst
            elif name.startswith("ossl_ec_GFp_mont_field"):
                args_count=5 if name.endswith("mul") else 4
                require(pointer(0)==GROUP and pointer(args_count-1)==CTX,"field helper group/context")
                a=pointer(2);b=pointer(3) if args_count==5 else a
                put(pointer(1),field[a]*field[b],"mul",(a,b))
            elif name in ("BN_mod_sub_quick","BN_mod_add_quick"):
                require(pointer(3)==FIELD,"modulus")
                a,b=pointer(1),pointer(2)
                if name=="BN_mod_sub_quick":put(pointer(0),field[a]-field[b],"sub",(a,b))
                else:put(pointer(0),field[a]+field[b],"add",(a,b))
            elif name=="BN_mod_lshift1_quick":
                require(pointer(2)==FIELD,"shift modulus")
                put(pointer(0),2*field[pointer(1)],"double",(pointer(1),))
            elif name=="BN_add":
                require(parity is True and pointer(0)==pointer(1) and pointer(2)==FIELD,"incorrect odd lift")
                lifted=True
            elif name=="BN_rshift1":
                require(parity is not None and lifted==parity,"integer halving before correction")
                src=field[pointer(1)]
                same(src,twice_y,"integer halving source")
                put(pointer(0),src/2,"half",(pointer(1),))
            else:raise ValueError(name)
            m.skip(lr,val)
        else:
            m.step(pc)
            nxt=m.reg("pc")
            check(nxt==nxt.evaluate(),"uncovered branch")
    check(m.reg("sp")==STACK,"stack");check(m.reg("pc")==RETURN,"return")
    check(m.reg("w0")== (dbl if dbl is not None else 1),"success propagation")
    for i,v in enumerate(saved,19):check(m.reg(f"x{i}")==v,"callee-saved register")
    require(depth==0 and gets==7*maximum,"unbalanced context")
    require(sym["ossl_ec_GFp_simple_add"][0] in m.visited,"native method was skipped")
    # Every instruction store must target the local frame or the intended output
    # object's curve/flag and Z metadata. Abstract helper writes were checked in put().
    out_z=field_addresses(out)[2]
    for loc,n in m.writes:
        address=loc.evaluate();check(loc==address,"unbounded write")
        require(STACK-256<=address<=STACK-n or
                (address,n) in ((out+40,4),(out+8,4),(out_z+8,4),(out_z+16,4)),"unframed write")
    result=tuple(field[i] for i in field_addresses(out))
    flag=word(out+40,4)
    if dbl is not None:
        require((ident and not pred) or (not ident and pred==[("h",True),("d",True)]),"doubling conditions")
    elif inf1 or inf2:
        source=right if inf1 else LEFT
        require(result==before[source],"wrong infinity copy")
        check(flag==flags[source],"copy flag")
    elif relation=="opposite":
        require(pred==[("h",True),("d",False)] and result[2]==0,"opposite points")
        check(flag==0,"infinity flag");check(word(out_z+8,4)==0,"zero top");check(word(out_z+16,4)==0,"zero sign")
    else:
        require(pred==[("h",False)],"generic condition")
        for actual,expected in zip(result,(expected_x,twice_y/2,expected_z),strict=True):
            same(actual,expected,"distinct-point Jacobian formula")
        check(flag==0,"generic projective flag")
    for pt in (LEFT,right):
        if pt!=out:
            require(tuple(field[i] for i in field_addresses(pt))==before[pt],"input destroyed")
            check(word(pt+40,4)==flags[pt],"input flag")
    m.check(*goals,*m.public_io)
    record={"instructions":m.steps,"addition_calls":len(calls),"scratch":gets}
    if operations:
        record["program"]={"steps":operations,"result":[names[i] for i in field_addresses(out)]}
    return record
