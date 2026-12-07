"""Actual normalized BN_div prelude, window cursors, correction, and output copy."""
from kernel import B,MASK,N,DivisionMachine,ands,window_entry,ESTIMATE_SP
from proof import DATA,DEN,DST,MOD,CTX,QUOT,TMP,NUM,SRC,SP,EXIT,limbs,norm_top,declared,eq
from machine import Value,constant


class WideMachine(DivisionMachine):
    """The input copy's NEON path is reached only for an order alignment of zero."""
    def step(self,pc,hook):
        op,text=self.code[pc]
        a=text.split(", ")
        def q(v):return "q"+v.split(".")[0][1:]
        if op in ("ushl","ext") or a[0].startswith("v") and op in ("neg","mov","orr") or op=="fmov":
            if op=="ushl":
                v=self.reg[q(a[2])]
                self.guards.append(eq(v,constant(0,128)))
                self.reg[q(a[0])]=self.reg[q(a[1])]
            elif op=="ext":
                assert a[0].endswith(".16b") and a[3]=="#8"
                self.reg[q(a[0])]=self.crop(self.join(self.reg[q(a[2])],self.reg[q(a[1])]),128,64)
            elif op=="neg":
                assert a[0].endswith(".2d")
                v=self.reg[q(a[1])]
                self.reg[q(a[0])]=self.join(self.op("sub",constant(0),self.crop(v,64,64)),
                                             self.op("sub",constant(0),self.crop(v,64)))
            elif op=="mov":
                self.reg[q(a[0])]=self.reg[q(a[1])]
            elif op=="orr":
                self.reg[q(a[0])]=self.op("orr",self.reg[q(a[1])],self.reg[q(a[2])])
            else:
                assert a[1].startswith("d")
                self.put(a[0],self.crop(self.reg["q"+a[1][1:]],64))
            self.touched.add(pc)
            return pc+4
        return super().step(pc,hook)


def clear_call(m,out=None):
    for reg in [*(f"x{i}" for i in range(19)),*(f"q{i}" for i in range(32))]:
        m.reg.pop(reg,None)
    m.flags={}
    if out is not None:m.put("x0",out)


def leaf_state(code, add, offset=0, product_bases=None):
    multiply=product_bases is not None
    n=6 if multiply or add else 7
    width=64*n
    m=WideMachine(code)
    m.set("sp",ESTIMATE_SP)
    for reg in range(19,30):m.put(f"x{reg}",Value(reg,64,f"old{reg}"))
    x=Value(7,width,"X");y=Value(9,width,"Y")
    pc,return_pc=(0x3a0da4,0x3a36dc) if multiply else (0x3a109c,0x3a35f0) if add else (0x3a1190,0x3a36fc)
    src,dst=product_bases if multiply else (DATA[NUM]+8*offset,DATA[NUM]+8*offset)
    for i in range(n):
        m.store(src+8*i,m.crop(x,64,64*i))
        if not multiply:m.store(DATA[TMP]+8*i,m.crop(y,64,64*i))
    m.set("x0",dst);m.set("x1",src);m.set("x30",return_pc)
    if multiply:
        m.set("w2",n);m.put("x3",Value(11,64,"factor"))
    else:
        m.set("x2",DATA[TMP]);m.set("w3",n)
    m.writable=[(dst,dst+8*n)]
    m.run(pc,return_pc)
    if m.guards:raise ValueError("data-dependent branch in word helper")
    if m.addr(m.read("sp"))!=ESTIMATE_SP or m.addr(m.read("x30"))!=return_pc:
        raise ValueError("word helper changed stack or return address")
    for reg in range(19,30):
        if m.read(f"x{reg}")!=Value(reg,64,f"old{reg}"):
            raise ValueError("word helper changed a callee-preserved register")
    # Arbitrary initial limb values are the same symbols at every layout. Exact
    # equality of the resulting SMT programs and outputs establishes relocation.
    output=[m.load(dst+8*i,64).term() for i in range(n)]
    signature=(tuple(m.defs),tuple(output),m.read("x0").term())
    return m,x,y,signature


def product_leaf_layout(code,parent_src,parent_dst):
    parent=leaf_state(code,False,product_bases=(parent_src,parent_dst))[3]
    actual=leaf_state(code,False,product_bases=(DATA[DEN],DATA[TMP]))[3]
    if actual!=parent:raise ValueError("multiplication leaf differs at the reached scratch layout")


def leaf(solver,code,add,wrong=False):
    n=6 if add else 7
    width=64*n
    m,x,y,signature=leaf_state(code,add)
    for offset in range(1,7):
        if leaf_state(code,add,offset)[3]!=signature:
            raise ValueError("word correction differs at a reached window offset")
    # Compare each stored limb to the independent elementary carry recurrence.
    # The integer identity below then identifies the assembled row and final bit.
    bit=constant(0,1)
    goals=[]
    for i in range(n):
        a=m.crop(m.crop(x,64,64*i),65);b=m.crop(m.crop(y,64,64*i),65)
        z=m.op("add" if add else "sub",m.op("add" if add else "sub",a,b),m.crop(bit,65))
        goals.append(eq(m.load(DATA[NUM]+8*i,64),m.crop(z,64)))
        bit=m.crop(z,1,64)
    if wrong:bit=m.op("eor",bit,constant(1,1))
    goals.append(eq(m.read("x0"),m.crop(bit,64)))
    m.prove(solver,declared("X",width)+"\n"+declared("Y",width),"true",ands(goals),
            expected="sat" if wrong else "unsat")


def row_algebra(solver,add):
    from kernel import solve
    n=6 if add else 7
    s=1 if add else -1
    decl=[f"(declare-const {c}{i} Int)" for i in range(n+1) for c in ("x","y","r","b")]
    def sum_row(prefix):
        return "(+ 0 "+" ".join(f"(* {B**i} {prefix}{i})" for i in range(n))+")"
    facts=["(assert (= b0 0))",f"(assert (<= 0 b{n} 1))"]
    for i in range(n):
        facts.extend(f"(assert (<= 0 {name}{i} {MASK}))" for name in ("x","y","r"))
        facts.append(f"(assert (= (+ x{i} (* {s} y{i}) (* {s} b{i})) (+ r{i} (* {s*B} b{i+1}))))")
    diff=f"(+ {sum_row('x')} (* {s} {sum_row('y')}))"
    limit=B**n
    condition=f"(>= {diff} {limit})" if add else f"(< {diff} 0)"
    goal=ands([f"(= {diff} (+ {sum_row('r')} (* {s*limit} b{n})))",
               f"(= {sum_row('r')} (mod {diff} {limit}))", f"(= b{n} (ite {condition} 1 0))"])
    solve(solver,"QF_LIA",[*decl,*facts,f"(assert (not {goal}))"])
    x=f"(+ a (* {s} b) (* {s} c))"
    lo=f"(mod {x} {B})"; bit=f"(div (mod {x} {2*B}) {B})"
    solve(solver,"QF_LIA",[*(f"(declare-const {v} Int)" for v in ("a","b","c")),
          f"(assert (and (<= 0 a {MASK}) (<= 0 b {MASK}) (<= 0 c 1)))",
          f"(assert (not (= {x} (+ {lo} (* {s*B} {bit})))))"])


def schedule(solver,code,entries,t,wrong=False):
    m=WideMachine(code)
    pc=lambda name:int(entries[name]["pc"],16)
    names={pc(k):k for k in entries}
    get=iter((QUOT,TMP,NUM,DEN)); balanced=[]
    for i in range(19,31):m.put(f"x{i}",Value(i,64,f"old{i}"))
    m.set("x30",EXIT);m.set("sp",SP)
    # Actual BN_mod_mul's inlined reduction convention, supplied by the product proof.
    m.set("x0",0);m.set("x1",DST);m.set("x2",SRC);m.set("x3",MOD);m.set("x4",CTX)
    for obj,base in DATA.items():
        m.store(obj,constant(base))
        if obj!=DST:
            # The pre-existing output's old metadata and magnitude are intentionally unavailable.
            m.store(obj+8,constant(t if obj==SRC else 6 if obj==MOD else 0,32))
            m.store(obj+16,constant(0,32))
    digits=[Value(i+3,64,f"x{i}") for i in range(t)]
    for i,x in enumerate(digits):m.store(DATA[SRC]+8*i,x)
    for i in range(6):m.store(DATA[MOD]+8*i,constant(N>>(64*i)))
    m.readonly=[(SRC,SRC+24),(DATA[SRC],DATA[SRC]+8*t),(MOD,MOD+24),(DATA[MOD],DATA[MOD]+48)]
    m.writable=[(SP-1024,SP),*((a,a+24) for a in DATA),*((b,b+104) for b in DATA.values())]
    declarations=[declared(f"x{i}",64) for i in range(t)]+[declared(f"old{i}",64) for i in range(19,31)]
    intermediate=[];reduced=None;expected_window=None;factor=None;prod=None
    count=max(1,t-5)
    def call(m,d):
        nonlocal reduced
        name=names[d];r=m.read
        def args(n):return tuple(m.addr(r(f"x{i}")) for i in range(n))
        out=None
        if name in ("BN_CTX_start","BN_CTX_get","BN_CTX_end"):
            assert args(1)==(CTX,)
            balanced.append(name)
            if name=="BN_CTX_get":out=constant(next(get))
        elif name=="BN_copy":
            assert args(2)==(DEN,MOD)
            for i in range(6):m.store(DATA[DEN]+8*i,m.load(DATA[MOD]+8*i,64))
            m.store(DEN+8,constant(6,32));m.store(DEN+16,constant(0,32))
            out=constant(DEN)
        elif name=="bn_wexpand":
            obj,need=args(2)
            limits={DST:6,NUM:max(7,t+1),TMP:7,QUOT:count}
            assert obj in limits and 0<need<=limits[obj]
            out=constant(obj)
        elif name=="memset":
            addr,byte,size=args(3)
            assert byte==0 and DATA[NUM]<=addr<=addr+size<=DATA[NUM]+56 and size%8==0
            for off in range(0,size,8):m.store(addr+off,constant(0))
            out=r("x0")
        elif name=="bn_mul_words":
            assert args(3)==(DATA[TMP],DATA[DEN],6)
            m.guards.append(eq(r("x3"),factor))
            assert prod is not None
            for i in range(6):m.store(DATA[TMP]+8*i,m.crop(prod,64,64*i))
            out=m.crop(prod,64,384)
        elif name in ("bn_sub_words","bn_add_words"):
            dest,a,b,n=args(4)
            assert dest==a==expected_window and b==DATA[TMP]
            assert n==(7 if name=="bn_sub_words" else 6)
            width=64*n
            left,right=limbs(m,a,n),limbs(m,b,n)
            if name=="bn_sub_words":
                value=m.op("sub",left,right);bit=m.comp("lo",left,right)
            else:
                value=m.op("add",m.crop(left,width+1),m.crop(right,width+1))
                bit=m.crop(value,1,width)
            for i in range(n):m.store(dest+8*i,m.crop(value,64,64*i))
            out=m.crop(bit,64)
        elif name=="bn_correct_top":
            assert args(1)==(DST,) and m.addr(m.load(DST+8,32))==6 and m.addr(m.load(DST+16,32))==0
            reduced=limbs(m,DATA[DST],6);m.store(DST+8,norm_top(m,reduced))
        else:return False
        clear_call(m,out)
        return True
    m.run(pc("BN_div"),0x3a3618,call)
    digit=lambda i:digits[i] if i<t else constant(0)
    checks=[eq(limbs(m,DATA[DEN],6),constant(N,384)),eq(m.load(DEN,64),constant(DATA[DEN])),
            eq(m.load(DEN+8,32),constant(6,32)),eq(m.load(DEN+16,32),constant(0,32)),
            eq(m.load(NUM,64),constant(DATA[NUM]))]
    for i in range(count+6):checks.append(eq(m.load(DATA[NUM]+8*i,64),digit(i)))
    def check(goals,expected="unsat"):
        m.prove(solver,"\n".join(declarations),"true",ands(goals),expected=expected)
        m.guards.clear()
    check(checks)
    m.readonly.extend(((DEN,DEN+24),(DATA[DEN],DATA[DEN]+48)))
    # Initially the prefix above the next digit contains at most five true input words.
    rem=m.load(DATA[NUM]+8*count,64)
    for i in range(count+1,count+6):rem=m.join(m.load(DATA[NUM]+8*i,64),rem)
    for j in range(count):
        i=count-1-j; base=DATA[NUM]+i*8;expected_window=base
        def addr(r):return m.addr(m.read(r))
        if j==1 and wrong=="stale-denominator-spill":
            m.store(addr("sp")+0x30,constant(TMP))
        if j==1 and wrong=="shifted-frame-pointer":
            m.set("x29",addr("x29")-8)
        top_words=window_entry(m,i)
        if (addr("x22"),addr("w19"),addr("x25"))!=(DATA[QUOT]+8*(i+1),j,6):
            raise ValueError("unexpected live correction cursor")
        w=limbs(m,base,7)
        check([eq(w,m.join(rem,digit(i))),
               *(eq(value,m.crop(w,64,64*position)) for value,position in zip(top_words,(6,5,4)))])
        # Independent window proof quantifies H,J,K and contracts the word division.
        # Its only memory write outside the called helper's private stack is fp-8.
        fp=addr("x29")
        m.store(fp-8,constant(addr("x8")-8))
        denominator=m.load(addr("sp")+0x30,64)
        # The nonsaturating path may write the inner word divider's private
        # frame. Discard it so later reads cannot use pre-call scratch contents.
        private_top=addr("sp")
        for private_slot in range(private_top-0x30,private_top,4):
            m.mem.pop(private_slot,None)
        clear_call(m)
        m.reg.pop("x30",None)  # helper-return and saturated branches differ here
        m.reg.pop("x21",None)
        factor=Value(4,64,f"e{j}")
        prod=Value(4*N,448,f"p{j}")
        declarations.extend([declared(factor.symbol,64),declared(prod.symbol,448)])
        m.put("x20",factor);m.put("x26",denominator)
        # Actual arithmetic, mask loop, add-back and transition to the next window.
        m.run(0x3a36c4,0x3a378c if i==0 else 0x3a3618,call)
        borrow=m.comp("lo",w,prod)
        adj=m.choose(borrow,constant(N,448),constant(0,448))
        fixed=m.op("add",m.op("sub",w,prod),adj)
        q=m.op("sub",factor,m.crop(borrow,64))
        post=[eq(limbs(m,base,7),fixed),eq(m.load(DATA[QUOT]+i*8,64),q)]
        # Ensure that future (less significant) unreached digits survive the overlapping window.
        post.extend(eq(m.load(DATA[NUM]+z*8,64),digit(z)) for z in range(i))
        for position,prior in intermediate:post.append(eq(m.load(DATA[QUOT]+position*8,64),prior))
        if wrong is True and j==count-1:post[0]=eq(limbs(m,base,7),m.op("add",fixed,constant(1,448)))
        check(post,"sat" if wrong and j==count-1 else "unsat")
        if wrong and j==count-1:return
        # Substitute the universally proved Euclidean step, with p_j = e_j*n.
        # Fresh r_j ranges over all six-word values (a strengthening of r_j<n).
        rem=Value(1,384,f"r{j}"); quotient=Value(2,64,f"q{j}")
        declarations.extend([declared(rem.symbol,384),declared(quotient.symbol,64)])
        for z in range(6):m.store(base+8*z,m.crop(rem,64,64*z))
        m.store(base+48,constant(0));m.store(DATA[QUOT]+8*i,quotient)
        intermediate.append((i,quotient))
    # The fixed-top division sets the normalized sign/width immediately before
    # copying back. Its parent's bn_correct_top then canonicalizes the destination.
    m.run(0x3a378c,0x3a37a4,call)
    check([eq(m.load(NUM+8,32),constant(6,32)),eq(m.load(NUM+16,32),constant(0,32)),
           eq(limbs(m,DATA[NUM],6),rem)])
    m.run(0x3a37a4,EXIT,call)
    if balanced!=["BN_CTX_start",*(["BN_CTX_get"]*4),"BN_CTX_end"]:
        raise ValueError("unbalanced BN_CTX callbacks")
    post=[eq(reduced,rem),eq(m.load(DST+8,32),norm_top(m,rem)),eq(m.load(DST+16,32),constant(0,32)),
          eq(m.read("w0"),constant(1,32)),eq(m.read("sp"),constant(SP)),eq(m.read("x30"),constant(EXIT))]
    post.extend(eq(m.read(f"x{i}"),Value(i,64,f"old{i}")) for i in range(19,30))
    check(post)
    return count
