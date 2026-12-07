"""Symbolically follow successful in-place BN_nnmod for the selected P-384 order."""
from machine import Machine, Value, constant, lit
from pathlib import Path
import hashlib
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"client-p384"))
from dispatch import CLIENT, GX, N, P, integration, selected, static_bindings

B=1<<64
MASK=B-1
SP=0x100000
DST,MOD,CTX,QUOT,TMP,NUM,DEN,SRC=[0x200000+0x100*i for i in range(8)]
DATA={a:0x300000+i*0x200 for i,a in enumerate((DST,MOD,QUOT,TMP,NUM,DEN,SRC))}
EXIT=0x500000
FUNCS=("BN_nnmod","BN_div","bn_div_fixed_top","bn_div_words","BN_num_bits_word",
       "bn_add_words","bn_sub_words","bn_mul_words","bn_correct_top","bn_lshift_fixed_top",
       "bn_rshift_fixed_top","BN_is_zero","BN_CTX_start","BN_CTX_get","BN_CTX_end","BN_copy",
       "bn_wexpand","memset","BN_bin2bn","BN_bn2binpad","BN_CTX_new","BN_free","BN_CTX_free",
       "read","write","__libc_start_main","EC_GROUP_new_by_curve_name","EC_GROUP_get0_order",
       "EC_GROUP_free","BN_is_negative","ossl_ecdsa_simple_verify_sig","BN_ucmp","BN_num_bits",
       "ossl_ec_group_do_inverse_ord","BN_mod_mul","EC_POINT_new","EC_POINT_mul",
       "EC_POINT_get_affine_coordinates")


def linked(elf):
    import capstone
    if capstone.__version__!="5.0.6":
        raise ValueError("expected Capstone 5.0.6")
    data,_,images=selected(elf)
    static_bindings(data,images)
    syms,_=integration.native.elf.machine.symbols(data)
    md=capstone.Cs(capstone.CS_ARCH_ARM64,capstone.CS_MODE_ARM)
    entries,code={},{}
    for name in FUNCS:
        [row]=[r for r in syms if r["symbol"]==name]
        pc,size=row["address"],row["size"]
        raw=integration.native.elf._linked_data(data,pc,size,5)
        entries[name]=dict(symbol=name,pc=hex(pc),bytes=size,sha256=hashlib.sha256(raw).hexdigest(),
                           aliases=[r["symbol"] for r in syms if r["address"]==pc and r["symbol"]!=name])
        for i in md.disasm(raw,pc):
            code[i.address]=(i.mnemonic,i.op_str)
    return entries,code


def initialize(code, symbolic_saved=False, machine_type=Machine):
    m=machine_type(code)
    for i in range(19,31):
        m.put(f"x{i}", Value(0x600000+i,64,f"old{i}" if symbolic_saved else None))
    m.set("sp",SP)
    m.set("x30",EXIT)
    return m


def declared(var,size):
    return f"(declare-const {var} (_ BitVec {size}))"


def eq(a,b):
    return f"(= {a.term()} {b.term()})"


def top_case(x,top):
    if top==0:
        return f"(= {x.term()} {lit(0,x.size)})"
    return (f"(and (bvuge {x.term()} {lit(B**(top-1),x.size)}) "+
            (f"(bvult {x.term()} {lit(B**top,x.size)})" if 64*top<x.size else "true")+")")


def correct_top(solver,code,only=None):
    for top in range(7) if only is None else [only]:
        y=Value(0 if top==0 else B**(top-1),384,"Y")
        m=initialize(code)
        m.set("x0",DST)
        m.store(DST,constant(DATA[DST]))
        m.store(DST+8,constant(6,32))
        m.store(DST+16,constant(0,32))
        for i in range(6):
            m.store(DATA[DST]+8*i,m.crop(y,64,64*i))
        m.run(0x3a728c,EXIT)
        kept=m.load(DATA[DST],256)
        high=m.load(DATA[DST]+32,128)
        checks=[eq(m.load(DST+8,32),constant(top,32)),eq(m.load(DST+16,32),constant(0,32)),
                eq(m.join(high,kept),y),eq(norm_top(m,y),constant(top,32))]
        m.prove(solver,declared("Y",384),top_case(y,top),"(and "+" ".join(checks)+")",
                expected="unsat" if only is None else "sat")
    return 7


class NarrowWordMachine(Machine):
    def step(self,pc,hook):
        if pc==0x3a1040:
            assert self.code[pc]==("ccmp","x14, x16, #0, eq")
            self.guards.append(eq(self.cond("eq"),constant(1,1)))
        return super().step(pc,hook)


def conditional_flags(solver,code,wrong=False):
    # Independent ARM NZCV definitions for subtract, checked for all lhs/rhs
    # on both outcomes of the incoming EQ predicate at the actual CCMP.
    for use_compare in ([False] if wrong else [False,True]):
        m=Machine(code)
        a=Value(3,64,"A"); b=Value(5,64,"B")
        m.put("x14",a);m.put("x16",b)
        m.flags={"eq":constant(int(use_compare),1)}
        assert m.step(0x3a1040,lambda m,pc:False)==0x3a1044
        diff=m.op("sub",a,b)
        n=m.crop(diff,1,63);z=m.comp("eq",diff,constant(0))
        c=m.op("eor",m.comp("lo",a,b),constant(1,1))
        axb=m.op("eor",a,b);axd=m.op("eor",a,diff)
        v=m.crop(m.op("and",axb,axd),1,63)
        if not use_compare:n=z=c=v=constant(0,1)
        def neg(x):return m.op("eor",x,constant(1,1))
        lt=m.op("eor",n,v)
        hi=m.op("and",c,neg(z))
        want={"eq":z,"ne":neg(z),"hs":c,"lo":neg(c),"hi":hi,"ls":neg(hi),
              "mi":n,"pl":neg(n),"vs":v,"vc":neg(v),"lt":lt,"ge":neg(lt),
              "gt":m.op("and",neg(z),neg(lt)),"le":m.op("orr",z,lt)}
        if wrong:want["hi"]=constant(1,1)
        props=[eq(m.cond(cond),flag) for cond,flag in want.items()]
        m.prove(solver,declared("A",64)+"\n"+declared("B",64),"true",
                "(and "+" ".join(props)+")",expected="sat" if wrong else "unsat")


def quotient_word(solver,code,only=None):
    """Prove bn_div_words(0,h,2^64-1), including the software half-word division."""
    edge=B-(1<<32)
    classes=[(0,f"(bvult H {lit(edge,64)})"),
             (edge,f"(and (bvuge H {lit(edge,64)}) (distinct H {lit(MASK,64)}))"),
             (MASK,f"(= H {lit(MASK,64)})")]
    for sample,condition in classes if only is None else [classes[only]]:
        m=initialize(code,machine_type=NarrowWordMachine)
        h=Value(sample,64,"H")
        m.set("x0",0); m.put("x1",h); m.set("x2",MASK)
        m.run(0x3a0f00,EXIT)
        goal=eq(m.read("x0"),m.crop(m.comp("eq",h,constant(MASK)),64))
        m.prove(solver,declared("H",64),condition,goal,expected="unsat" if only is None else "sat")
    return len(classes)


def limbs(m,p,count):
    v=m.load(p,64)
    for i in range(1,count):
        v=m.join(m.load(p+8*i,64),v)
    return v


def norm_top(m,val):
    top=constant(0,32)
    for i in range(6):
        z=m.comp("eq",m.crop(val,64,64*i),constant(0))
        top=m.choose(z,top,constant(i+1,32))
    return top


def success(solver,code,entries,top,sample,high_case,*,separate=True,mutant=None,failure=None):
    """Input classes cover every unsigned 384-bit value and both quotient estimates."""
    names={int(e["pc"],16):name for name,e in entries.items()}
    m=initialize(code,symbolic_saved=True)
    src=SRC if separate else DST
    x=Value(sample,384,"X")
    for bn,ptr in DATA.items():
        m.store(bn,constant(ptr))
        m.store(bn+8,constant(top if bn==src else 6 if bn==MOD else 0,32))
        m.store(bn+16,constant(0,32))
    for i in range(6):
        # Never initialize bytes above the canonical input top. Stale reads fail.
        if i<top:
            m.store(DATA[src]+8*i,m.crop(x,64,64*i))
        m.store(DATA[MOD]+8*i,constant(N>>(64*i)))
    m.readonly=[(MOD,MOD+24),(DATA[MOD],DATA[MOD]+48)]
    m.writable=[(SP-1024,SP),*((a,a+24) for a in DATA),*((p,p+56) for p in DATA.values())]
    if separate:
        m.readonly.extend(((SRC,SRC+24),(DATA[SRC],DATA[SRC]+48)))
    m.set("x0",DST); m.set("x1",src); m.set("x2",MOD); m.set("x3",CTX)
    scratch=iter((QUOT,TMP,NUM,DEN))
    calls=[]
    final_roots=[]
    failed=[]
    def contract(machine,dst):
        name=names[dst]
        if name not in ("BN_CTX_start","BN_CTX_get","BN_CTX_end","BN_copy",
                        "bn_wexpand","memset","bn_div_words","bn_correct_top"):
            return False
        r=machine.read
        arg=lambda i:machine.addr(r(f"x{i}"))
        calls.append(name)
        if name in ("BN_CTX_start","BN_CTX_end","BN_CTX_get"):
            assert arg(0)==CTX
            out=None
            if name=="BN_CTX_get":
                slot=next(scratch)
                if failure==(name,calls.count(name)):
                    failed.append(name)
                # A failed BN_CTX frame returns NULL on subsequent gets until end.
                out=constant(0 if failed else slot)
        elif name=="BN_copy":
            assert (arg(0),arg(1))==(DEN,MOD)
            for i in range(6):
                machine.store(DATA[DEN]+8*i,machine.load(DATA[MOD]+8*i,64))
            machine.store(DEN+8,machine.load(MOD+8,32))
            machine.store(DEN+16,machine.load(MOD+16,32))
            out=constant(DEN)
            if failure==(name,1):
                failed.append(name)
                out=constant(0)
        elif name=="bn_wexpand":
            assert arg(0) in (DST,NUM,QUOT,TMP) and 1<=arg(1)<=7
            out=r("x0")
            if failure==(name,calls.count(name)):
                failed.append(name)
                out=constant(0)
        elif name=="memset":
            addr,byte,length=arg(0),arg(1),arg(2)
            assert byte==0 and addr>=DATA[NUM] and addr+length<=DATA[NUM]+56 and length%8==0
            for off in range(0,length,8):
                machine.store(addr+off,constant(0))
            out=r("x0")
        elif name=="bn_div_words":
            machine.guards.extend((eq(r("x0"),constant(0)),eq(r("x2"),constant(MASK))))
            # Proven by quotient_word for every possible second argument.
            bit=machine.comp("eq",r("x1"),constant(MASK))
            out=machine.crop(bit,64)
        else:
            assert arg(0)==DST and machine.addr(machine.load(DST+8,32))==6
            assert machine.addr(machine.load(DST+16,32))==0
            v=limbs(machine,DATA[DST],6)
            machine.store(DST+8,norm_top(machine,v))
            final_roots.append(v)
            out=None
        # Opaque calls may clobber all volatile scalar/SIMD registers and flags.
        for reg in [*(f"x{i}" for i in range(19)),*(f"q{i}" for i in range(32))]:
            machine.reg.pop(reg,None)
        machine.flags={}
        if out is not None:
            machine.put("x0",out)
        return True

    premise=domain(m,x,top,high_case)
    decls=declared("X",384)+"\n"+"\n".join(declared(f"old{i}",64) for i in range(19,31))
    start=int(entries["BN_nnmod"]["pc"],16)
    if failure is not None:
        m.run(start,EXIT,contract)
        if len(failed)!=1 or calls.count("BN_CTX_end")!=1 or final_roots:
            raise ValueError("failure missing or did not follow cleanup")
        checks=[eq(m.read("w0"),constant(0,32)),eq(m.read("sp"),constant(SP))]
        checks.extend(eq(m.read(f"x{i}"),Value(0x600000+i,64,f"old{i}")) for i in range(19,30))
        m.prove(solver,decls,premise,"(and "+" ".join(checks)+")")
        return m.touched
    m.run(start,0x3a36c4,contract)
    q=m.read("x20")
    q_expected=1 if high_case=="both_max" else 0
    checks=[eq(q,constant(q_expected)),eq(limbs(m,DATA[NUM],7),m.crop(x,448)),
            eq(limbs(m,DATA[DEN],6),constant(N,384))]
    m.prove(solver,decls,premise,"(and "+" ".join(checks)+")",
            expected="sat" if mutant=="estimate" else "unsat")
    if mutant=="estimate":
        return m.touched
    # Substitute the proven constant; this is important for multiplication scalability.
    m.set("x20",q_expected)
    m.guards.clear()
    m.run(0x3a36c4,EXIT,contract)
    if calls.count("BN_CTX_start")!=1 or calls.count("BN_CTX_end")!=1 or len(final_roots)!=1:
        raise ValueError("unbalanced context or missing normalization")
    n=constant(N,384)
    expected=m.choose(m.comp("lo",x,n),x,m.op("sub",x,n))
    carry=limbs(m,DATA[NUM],7)
    qfinal=m.load(DATA[QUOT],64)
    expectq=m.crop(m.choose(m.comp("lo",x,n),constant(0,1),constant(1,1)),64)
    checks=[eq(final_roots[0],expected),eq(limbs(m,DATA[DST],6),expected),
            eq(carry,m.crop(expected,448)),eq(qfinal,expectq),
            eq(m.read("w0"),constant(1,32)),eq(m.load(DST+8,32),norm_top(m,expected)),
            eq(m.load(DST+16,32),constant(0,32)),eq(m.read("sp"),constant(SP)),
            eq(m.read("x30"),constant(EXIT))]
    checks.extend(eq(m.read(f"x{i}"),Value(0x600000+i,64,f"old{i}")) for i in range(19,30))
    m.prove(solver,decls,premise,"(and "+" ".join(checks)+")",expected="sat" if mutant else "unsat")
    return m.touched


def euclidean(solver):
    import subprocess
    query=f"""(set-logic QF_LIA)
(declare-const x Int)
(define-fun r () Int (ite (< x {N}) x (- x {N})))
(define-fun q () Int (ite (< x {N}) 0 1))
(assert (and (<= 0 x) (< x {P})))
(assert (not (and (< {P} (* 2 {N})) (= (+ (* q {N}) r) x)
                  (<= 0 r) (< r {N}) (= (mod x {N}) r))))
(check-sat)"""
    ans=subprocess.run([solver,"-in"],input=query,text=True,capture_output=True,check=True,timeout=15)
    if ans.stdout.strip()!="unsat" or ans.stderr:
        raise ValueError(ans.stdout)


CASES=[(i,0 if i==0 else B**(i-1),"zero") for i in range(6)]
CASES.extend([(6,B**5,"middle"),(6,MASK*B**5,"max"),
              (6,MASK*B**5+MASK*B**4,"both_max")])


def domain(m,x,top,high_case):
    # Keep an explicit correspondence between the high-word classes and X.
    h=m.crop(x,64,320); k=m.crop(x,64,256)
    if high_case=="zero":
        high=f"(= {h.term()} {lit(0,64)})"
    elif high_case=="middle":
        high=f"(and (distinct {h.term()} {lit(0,64)}) (distinct {h.term()} {lit(MASK,64)}))"
    else:
        sub="=" if high_case=="both_max" else "distinct"
        high=f"(and (= {h.term()} {lit(MASK,64)}) ({sub} {k.term()} {lit(MASK,64)}))"
    return f"(and {top_case(x,top)} {high})"

def partitions(solver):
    def exactly_one(classes):
        any_class="(or "+" ".join(classes)+")"
        excl=[f"(not (and {a} {b}))" for i,a in enumerate(classes) for b in classes[:i]]
        return "(and "+" ".join([any_class,*excl])+")"
    m=Machine({})
    x=Value(0,384,"X")
    classes=[domain(m,x,top,tag) for top,_,tag in CASES]
    m.prove(solver,declared("X",384),"true",exactly_one(classes))
    m.prove(solver,declared("X",384),"true",exactly_one([top_case(x,t) for t in range(7)]))
    edge=lit(B-(1<<32),64)
    hi=lit(MASK,64)
    m=Machine({})
    m.prove(solver,declared("H",64),"true",exactly_one([f"(bvult H {edge})",
            f"(and (bvuge H {edge}) (distinct H {hi}))",f"(= H {hi})"]))


def scratch_separation(solver,code):
    # The compiler’s vector add-back path tests the unsigned distance between
    # the product and divisor bases. Valid nonoverlapping arrays always select
    # the same branch as the representative scratch layout.
    if [code[pc] for pc in (0x3a3708,0x3a371c,0x3a3720,0x3a3724)]!=[
        ("ldr","x9, [x26]"),("sub","x10, x2, x9"),("cmp","x10, #0x20"),("b.lo","#0x3a3764")]:
        raise ValueError("changed scratch-distance dispatch")
    m=Machine({})
    a=Value(0x10000,64,"D"); b=Value(0x20000,64,"T")
    end_a=m.op("add",a,constant(48)); end_b=m.op("add",b,constant(56))
    premise=(f"(and (bvugt {end_a.term()} D) (bvugt {end_b.term()} T) "+
             f"(or (bvule {end_a.term()} T) (bvule {end_b.term()} D)))")
    delta=m.op("sub",b,a)
    m.prove(solver,declared("D",64)+"\n"+declared("T",64),premise,
            f"(bvuge {delta.term()} {lit(32,64)})")



def callback(code,entries,comparison):
    # Follow the accepted enclosing callback with the same public helper outcomes
    # used by the parent equation proof; bind addresses of source and destination.
    m=initialize(code)
    sig,r,s,group,point,pub,digest,u2,md=(0x700000+32*i for i in range(9))
    for reg,value in {19:CTX,20:sig,21:group,23:pub,27:48,28:digest}.items():
        m.set(f"x{reg}",value)
    m.store(sig,constant(r)); m.store(sig+8,constant(s))
    ctx_slots=iter((DST,u2,md,SRC))
    names={int(e["pc"],16):name for name,e in entries.items()}
    path=[]
    def call(machine,target):
        name=names[target]
        path.append(name)
        def args(n):
            return tuple(machine.addr(machine.read(f"x{i}")) for i in range(n))
        if name=="BN_CTX_get":
            assert args(1)==(CTX,)
            out=next(ctx_slots)
        elif name=="EC_GROUP_get0_order":
            assert args(1)==(group,)
            out=MOD
        elif name in ("BN_is_zero","BN_is_negative"):
            assert args(1)[0] in (r,s)
            out=0
        elif name=="BN_ucmp":
            a,b=args(2)
            if b==MOD:
                assert a in (r,s)
                out=-1
            else:
                if (a,b)!=(DST,r):
                    raise ValueError("callback comparison uses different slots")
                out=comparison
        elif name=="BN_num_bits":
            assert args(1)==(MOD,)
            out=384
        elif name=="BN_bin2bn":
            assert args(3)==(digest,48,md)
            out=md
        elif name=="ossl_ec_group_do_inverse_ord":
            assert args(4)==(group,u2,s,CTX)
            out=1
        elif name=="BN_mod_mul":
            assert args(5) in ((DST,md,u2,MOD,CTX),(u2,r,u2,MOD,CTX))
            out=1
        elif name=="EC_POINT_new":
            assert args(1)==(group,)
            out=point
        elif name=="EC_POINT_mul":
            assert args(6)==(group,point,DST,pub,u2,CTX)
            out=1
        elif name=="EC_POINT_get_affine_coordinates":
            assert args(5)==(group,point,SRC,0,CTX)
            out=1
        elif name=="BN_nnmod":
            if args(4)!=(DST,SRC,MOD,CTX):
                raise ValueError("callback reduction uses different slots")
            out=1
        else:
            raise ValueError("unmodeled callback successor "+name)
        for i in range(19):
            machine.reg.pop(f"x{i}",None)
        machine.flags={}
        machine.set("x0",out)
        return True
    m.run(0x3cb9ac,0x3cbcd4,call)
    if path.count("BN_CTX_get")!=4 or path[-3:]!=["EC_POINT_get_affine_coordinates","BN_nnmod","BN_ucmp"]:
        raise ValueError("unexpected successful callback tail")
    if m.addr(m.read("w20"))!=int(comparison==0):
        raise ValueError("wrong callback comparison result")
