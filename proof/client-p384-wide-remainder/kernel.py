"""One quotient digit and the complete finite P-384 long-division recurrence."""
from pathlib import Path
import re
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"client-p384-remainder"))
from proof import B, MASK, N, DATA, DEN, NUM, SP, declared, eq
from machine import Machine, Value, constant, lit


def ands(items):
    items=list(items)
    return "(and "+" ".join(items)+")" if items else "true"


def solve(solver,logic,lines,expected="unsat"):
    q="\n".join([f"(set-logic {logic})",*lines,"(check-sat)"])
    r=subprocess.run([solver,"-in"],input=q,text=True,capture_output=True,timeout=95,check=True)
    if r.stdout.strip()!=expected or r.stderr:
        raise ValueError(f"{logic}: expected {expected}, found {r.stdout!r} {r.stderr!r}")


def math_digit(solver,wrong=False):
    """Show the refined three-word estimate may overestimate by at most one."""
    # V = h*B^6 + j*B^5 + k*B^4 + tail, V < B*n.
    ds=[f"(declare-const {v} Int)" for v in ("h","j","k","tail")]
    ds.extend([f"(assert (and (<= 0 h {MASK}) (<= 0 j {MASK}) (<= 0 k {MASK}) (<= 0 tail) (< tail {B**4})))",
        f"(define-fun v () Int (+ (* h {B**6}) (* j {B**5}) (* k {B**4}) tail))",
        f"(assert (< v {B*N}))",
        f"(define-fun a () Int (+ (* h {B}) j))",
        f"(define-fun e () Int (+ h (ite (>= (+ h j) {MASK}) 1 0)))",
        f"(define-fun rem () Int (- a (* e {MASK})))",
        f"(define-fun reduce () Bool (> (* e {MASK}) (+ (* rem {B}) k)))",
        f"(define-fun d () Int (ite (= h {MASK}) {MASK} (ite reduce (- e 1) e)))",
        f"(define-fun borrow () Int (ite (< v (* d {N})) 1 0))",
        f"(define-fun q () Int (- d borrow))",
        f"(define-fun r () Int (+ (- v (* d {N})) (* borrow {N})))"])
    extra=f"(= r (mod v {N}))" if not wrong else "(= q d)"
    goal=ands([f"(=> (< h {MASK}) (and (= e (div a {MASK})) (<= 0 e {MASK}) (<= 0 rem) (< rem {MASK}) (= rem (mod (+ j e) {B}))))",
               f"(< (* d {N}) {B**7})",f"(<= 0 (* d {N}))",
               f"(<= 0 d {MASK})",f"(<= (* (- d 1) {N}) v)",f"(< v (* (+ d 1) {N}))",
               f"(<= 0 q {MASK})",f"(<= 0 r)",f"(< r {N})",f"(= v (+ (* q {N}) r))",f"(< r {B**6})",
               f"(= q (mod (- d borrow) {B}))",
               f"(= r (mod (+ (mod (- v (* d {N})) {B**7}) (* borrow {N})) {B**7}))",extra])
    solve(solver,"QF_LIA",[*ds,f"(assert (not {goal}))"],"sat" if wrong else "unsat")


def recurrence(solver,t,wrong=False):
    count=max(1,t-5)
    ds=[f"(declare-const x{i} Int)" for i in range(t)]
    ds += [f"(assert (<= 0 x{i} {MASK}))" for i in range(t)]
    def chunks(lo,hi):
        return "(+ 0 "+" ".join(f"(* {B**(i-lo)} x{i})" for i in range(lo,hi))+" 0)"
    ds += [f"(define-fun x () Int {chunks(0,t)})",
           f"(define-fun r0 () Int {chunks(count,t)})","(define-fun p0 () Int 0)"]
    claims=[f"(<= 0 r0)",f"(< r0 {N})"]
    # Discharge the initial invariant before assuming any window postconditions.
    solve(solver,"QF_LIA",[*ds,"(assert (not "+ands(claims)+"))"])
    for j in range(1,count+1):
        i=count-j; digit=f"x{i}" if i<t else "0"
        radix=B-1 if wrong and j==count else B
        ds.extend([f"(define-fun w{j} () Int (+ (* {radix} r{j-1}) {digit}))",
                   f"(declare-const q{j} Int)",f"(declare-const r{j} Int)",
                   f"(define-fun p{j} () Int (+ (* {B} p{j-1}) q{j}))",
                   # Previously established generic one-digit postcondition.
                   f"(assert (and (<= 0 r{j}) (< r{j} {N}) (<= 0 q{j} {MASK}) (= w{j} (+ (* q{j} {N}) r{j}))))"])
        claims.extend([f"(<= 0 w{j})",f"(< w{j} {B*N})"])
    claims.extend([f"(= x (+ (* p{count} {N}) r{count}))",f"(= r{count} (mod x {N}))"])
    solve(solver,"QF_LIA",[*ds,"(assert (not "+ands(claims)+"))"],"sat" if wrong else "unsat")
    return count


def udiv_lemma(solver):
    # Base-2^32 high/low decomposition for hardware UDIV by its top halfword.
    m=(1<<32)-1
    solve(solver,"QF_LIA",["(declare-const a Int)","(declare-const b Int)",
        f"(assert (and (<= 0 a {m}) (<= 0 b {m})))",
        f"(define-fun d () Int (+ a (ite (>= (+ a b) {2*m}) 2 (ite (>= (+ a b) {m}) 1 0))))",
        f"(assert (not (and (<= 0 d {MASK}) (= d (div (+ (* a {m+1}) b) {m})))))"])


class DivisionMachine(Machine):
    def op(self,name,a,b):
        if name=="udiv":
            if a.size!=64 or b.symbol is not None or b.value!=(1<<32)-1:
                raise ValueError("unexpected hardware division operands")
            hi=self.crop(self.crop(a,32,32),64); lo=self.crop(self.crop(a,32),64)
            tot=super().op("add",hi,lo)
            step=self.choose(self.comp("lo",tot,constant(b.value)),constant(0),
                self.choose(self.comp("lo",tot,constant(2*b.value)),constant(1),constant(2)))
            return super().op("add",hi,step)
        if name=="mul":
            if b.symbol is not None:
                a,b=b,a
            if b.symbol is None and b.value>0 and ((b.value+1)&b.value)==0:
                # Multiply by 2^k-1 in the same bit-vector ring.
                k=b.value.bit_length()
                return super().op("sub",super().op("lsl",a,constant(k,a.size)),a)
        return super().op(name,a,b)


def word_quotient(m,h,j):
    return m.op("add",h,m.crop(m.choose(m.comp("lo",j,m.op("sub",constant(MASK),h)),
                                       constant(0,1),constant(1,1)),64))


def estimate_goal(m,h,j,k):
    e=word_quotient(m,h,j)
    rem=m.op("add",j,e)  # j - e*(B-1), mod B
    # e*M in 128 bits and B*rem+k in its natural concatenation.
    prod=m.op("mul",m.crop(e,128),constant(MASK,128))
    dec=m.comp("hi",prod,m.join(rem,k))
    return m.choose(m.comp("eq",h,constant(MASK)),constant(MASK),
                    m.op("sub",e,m.crop(dec,64)))


# BN_div saves 0x40 bytes. Its fixed-top callee allocates another 0xc0.
ESTIMATE_SP=SP-0x100
WORD_RETURN=0x3a3654


def window_entry(m,index):
    """Check every live register and stack load consumed by the estimate cut."""
    base=DATA[NUM]+8*index
    sp=m.addr(m.read("sp"))
    if sp!=ESTIMATE_SP or m.addr(m.read("x29"))!=sp+0x60:
        raise ValueError("quotient estimate frame does not match its linked base")
    if m.addr(m.load(sp+0x30,64))!=DEN:
        raise ValueError("quotient estimate denominator spill differs from its descriptor")
    if m.addr(m.load(sp+0x18,64))!=MASK:
        raise ValueError("quotient estimate high divisor limb differs")
    expected={"x8":base+48,"x23":base+48,"x27":MASK,"x28":base+8,"x26":DEN}
    if any(m.addr(m.read(reg))!=v for reg,v in expected.items()):
        raise ValueError("quotient estimate live input registers differ")
    return tuple(m.load(base+8*i,64) for i in (6,5,4))


def estimate_path(code,values,which,index=0):
    m=DivisionMachine(code)
    h,j,k=[Value(v,64,t) for v,t in zip(values,("H","J","K"))]
    m.set("sp",ESTIMATE_SP)
    if which in ("half_hi","half_lo"):
        u=1<<32
        h_hi=m.crop(h,32,32); h_lo=m.crop(h,32)
        digit=m.crop(j,32,32 if which=="half_hi" else 0)
        raw=m.op("add",m.crop(m.join(h_lo,digit),65),m.crop(h_hi,65))
        adj=m.choose(m.comp("lo",raw,constant(MASK,65)),constant(0,1),constant(1,1))
        q=m.op("add",h_hi,m.crop(adj,32))
        rem=m.crop(m.op("sub",raw,m.choose(adj,constant(MASK,65),constant(0,65))),64)
        if which=="half_hi":
            m.set("x30",WORD_RETURN)
            m.put("x0",h);m.put("x1",j);m.set("x2",MASK)
            for i in range(19,30):m.put(f"x{i}",Value(i,64,f"old{i}"))
            m.writable=[(ESTIMATE_SP-0x30,ESTIMATE_SP)]
            m.run(0x3a0f00,0x3a1000)
            expected_low=m.shift(m.crop(m.crop(j,32),64),"lsl",constant(32))
            goal=ands([eq(m.op("sub",m.read("w11"),m.read("w13")),q),eq(m.read("x10"),rem),
                       eq(m.read("x12"),expected_low),eq(m.read("x8"),constant(u-1)),
                       eq(m.read("x9"),constant(u-1)),eq(m.read("sp"),constant(ESTIMATE_SP-0x30)),
                       eq(m.load(ESTIMATE_SP-0x30+8,64),constant(WORD_RETURN)),
                       *(eq(m.read(f"x{i}"),Value(i,64,f"old{i}")) for i in range(22,29)),
                       *(eq(m.load(ESTIMATE_SP-0x30+off,64),Value(i,64,f"old{i}"))
                         for off,i in ((0,29),(16,21),(32,20),(40,19)))])
        else:
            frame=ESTIMATE_SP-0x30
            m.set("sp",frame)
            hi_before=m.crop(j,32,32); borrow_before=m.crop(k,32)
            m.put("w11",hi_before); m.put("w13",borrow_before)
            m.put("x10",h);m.put("x12",m.shift(m.crop(digit,64),"lsl",constant(32)))
            m.set("x8",u-1);m.set("x9",u-1)
            for i in range(22,29):m.put(f"x{i}",Value(i,64,f"old{i}"))
            for off,val in [(0,29),(8,WORD_RETURN),(16,21),(32,20),(40,19)]:
                m.store(frame+off,constant(val) if off==8 else Value(val,64,f"old{val}"))
            m.writable=[(0,0)]  # no stores are permitted after the split
            m.run(0x3a1000,WORD_RETURN)
            goal=ands([eq(m.read("x0"),m.join(m.op("sub",hi_before,borrow_before),q)),
                       eq(m.read("sp"),constant(ESTIMATE_SP)),eq(m.read("x30"),constant(WORD_RETURN)),
                       *(eq(m.read(f"x{i}"),Value(i,64,f"old{i}")) for i in range(19,30))])
        pre=f"(bvult H {lit(MASK,64)})"
        return m,pre,goal
    else:
        base=DATA[NUM]+8*index
        fp=ESTIMATE_SP+0x60
        m.set("x29",fp)
        m.set("x23",base+48);m.set("x8",base+48);m.set("x28",base+8);m.set("x27",MASK)
        for i in (19,22,24,25):m.put(f"x{i}",Value(i,64,f"old{i}"))
        m.set("x26",DEN)
        m.writable=[(fp-8,fp)]
        m.store(ESTIMATE_SP+0x18,constant(MASK));m.store(ESTIMATE_SP+0x30,constant(DEN))
        for pos,v in [(6,h),(5,j),(4,k)]:m.store(base+8*pos,v)
        reached=window_entry(m,index)
        entry=[eq(actual,wanted) for actual,wanted in zip(reached,(h,j,k))]
        def summarize(m,d):
            if d!=0x3a0f00:raise ValueError("unexpected estimate call")
            m.guards.extend([f"(bvult H {lit(MASK,64)})",eq(m.read("x0"),h),eq(m.read("x1"),j),eq(m.read("x2"),constant(MASK))])
            v=word_quotient(m,m.read("x0"),m.read("x1"))
            for i in range(19):m.reg.pop(f"x{i}",None)
            m.flags={};m.put("x0",v)
            return True
        m.run(0x3a3618,0x3a36c4,summarize)
        result=m.read("x20");expected=estimate_goal(m,h,j,k)
        # The caller may retain arbitrary values in all four untouched registers.
        preserved=[eq(m.read(f"x{i}"),Value(i,64,f"old{i}")) for i in (19,22,24,25)]
        frame_checks=[eq(m.load(fp-8,64),constant(base+40)),eq(m.read("x26"),constant(DEN))]
        for reg,value in {"sp":ESTIMATE_SP,"x29":fp,"x23":base+48,"x27":MASK,"x28":base+8}.items():
            frame_checks.append(eq(m.read(reg),constant(value)))
        goal=ands([*entry,*preserved,*frame_checks,eq(result,expected)])
        pre="true"
    return m,pre,goal


def paths(solver,code,which,index=0):
    decls=path_declarations()
    definitions=[];seen=[];values=(0,0,0)
    for i in range(60):
        m,pre,goal=estimate_path(code,values,which,index)
        path=ands(m.guards)
        # Each obligation is proved for every input following this actual trace.
        try:
            solve(solver,"QF_BV",[*decls,*m.defs,f"(assert {pre})",f"(assert {path})",
                                 f"(assert (not {goal}))"])
        except Exception as exc:
            raise ValueError(f"{which} trace {i}, seed {values}") from exc
        prefix=f"p{i}_"
        rename=lambda s:re.sub(r"\bt([0-9]+)\b",lambda m:prefix+m[1],s)
        definitions.extend(rename(d) for d in m.defs);seen.append(rename(path))
        lines=["(set-logic QF_BV)",*decls,*definitions,f"(assert {pre})",
               "(assert (not (or "+" ".join(seen)+")))","(check-sat)"]
        p=subprocess.run([solver,"-in"],input="\n".join(lines),text=True,capture_output=True,timeout=90,check=True)
        if p.stdout.strip()=="unsat":
            return len(seen)
        if p.stdout.strip()!="sat":
            raise ValueError("could not decide coverage "+p.stdout)
        p=subprocess.run([solver,"-in"],input="\n".join([*lines,"(get-value (H J K))"]),text=True,
                         capture_output=True,timeout=90,check=True)
        words=re.findall(r"\(([HJK]) #x([0-9a-f]{16})\)",p.stdout)
        if [n for n,v in words]!=["H","J","K"]:raise ValueError(p.stdout)
        values=tuple(int(v,16) for n,v in words)
    raise ValueError("too many distinct division paths")


def half_join(solver):
    u=1<<32
    ds=[f"(declare-const {v} Int)" for v in ("h","hi","lo","x","y","q","r","t","s")]
    ds.extend([f"(assert (and (<= 0 h) (< h {MASK}) (<= 0 hi {u-1}) (<= 0 lo {u-1})))",
        f"(assert (= h (+ (* x {u}) y)))",f"(assert (and (<= 0 x {u-1}) (<= 0 y {u-1})))",
        f"(define-fun raw () Int (+ (* y {u}) hi x))",
        f"(define-fun bit () Int (ite (>= raw {MASK}) 1 0))",
        "(assert (= q (+ x bit)))",f"(assert (= r (- raw (* bit {MASK}))))"])
    # Establish the next half's entry condition without its postcondition.
    single=ands([f"(= (+ (* h {u}) hi) (+ (* q {MASK}) r))",f"(<= 0 q {u-1})",
                 f"(<= 0 r)",f"(< r {MASK})",f"(<= 0 raw)",f"(< raw {2**65})"])
    solve(solver,"QF_LIA",[*ds,f"(assert (not {single}))"])
    ds.extend([
        # Identical half-step theorem instantiated on r and lo.
        f"(assert (and (= (+ (* r {u}) lo) (+ (* t {MASK}) s)) (<= 0 t {u-1}) (<= 0 s) (< s {MASK})))",
        f"(define-fun j () Int (+ (* hi {u}) lo))",
        f"(define-fun expected () Int (+ h (ite (>= (+ h j) {MASK}) 1 0)))"])
    goal=ands([f"(= (+ (* h {u}) hi) (+ (* q {MASK}) r))",f"(<= 0 q {u-1})",
               f"(<= 0 r)",f"(< r {MASK})",f"(= (+ (* q {u}) t) expected)",
               f"(= expected (div (+ (* h {B}) j) {MASK}))"])
    solve(solver,"QF_LIA",[*ds,f"(assert (not {goal}))"])


def path_declarations():
    return [declared(t,64) for t in ("H","J","K",*(f"old{i}" for i in range(19,30)))]


def rewrite_mul(solver):
    for width in (64,128):
        for k in (32,64):
            solve(solver,"QF_BV",[declared("X",width),
                      f"(assert (distinct (bvmul X {lit((1<<k)-1,width)}) (bvsub (bvshl X {lit(k,width)}) X)))"])


def next_window_bound(solver):
    solve(solver,"QF_LIA",["(declare-const r Int)","(declare-const digit Int)",
          f"(assert (and (<= 0 r) (< r {N}) (<= 0 digit {MASK})))",
          f"(assert (not (and (<= 0 (+ (* {B} r) digit)) (< (+ (* {B} r) digit) {B*N}))))"])


def callback_products(solver):
    """Specialize the arbitrary numerator theorem to both actual callback factors."""
    cap=B**6
    decl=[f"(declare-const {v} Int)" for v in ("digest","r","w")]
    facts=[f"(assert (and (<= 0 digest) (< digest {cap}) (< 0 r {N}) (<= 0 w) (< w {N})))"]
    def product(name,factor):
        return f"(define-fun {name} () Int (* {factor} w))"
    prefix=[*decl,*facts,product("t1","digest"),product("t2","r")]
    within=ands([f"(<= 0 t1)",f"(< t1 {B**12})",f"(<= 0 t2)",f"(< t2 {B**12})"])
    solve(solver,"QF_NIA",[*prefix,f"(assert (not {within}))"])
    # Each complete linked quotient and canonical destination satisfy this
    # Euclidean postcondition, already proved for every input in this domain.
    for i in (1,2):
        prefix.extend([f"(declare-const q{i} Int)",f"(declare-const u{i} Int)",
            f"(assert (and (= t{i} (+ (* q{i} {N}) u{i})) (<= 0 u{i}) (< u{i} {N})))"])
    outputs=ands([f"(= u1 (mod (* digest w) {N}))",f"(= u2 (mod (* r w) {N}))"])
    solve(solver,"QF_NIA",[*prefix,f"(assert (not {outputs}))"])
