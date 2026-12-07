"""Bind intermediate and output BIGNUMs at the actual selected calls."""
from collections import Counter
from linked_context import Run,expected,record,B,R,P,N
from dispatch import B as CURVE_B,GX,GY,GROUP_METHOD,KEY_METHOD


def require(test,message):
    if not test:
        raise ValueError(message)


class CutMismatch(ValueError):
    """Specific observable/operand failure used by the checker controls."""


def matched(test,message):
    if not test:
        raise CutMismatch(message)


class Audited(Run):
    def __init__(self,image):
        super().__init__(image)
        self.frames=Counter()
        self.gotten={}
        self.pool=Counter()
        self.returning={}
        self.setup=None
        self.cuts=Counter()
        self.writable_reads=set()
        self.symbol_entries=Counter()
        self.last_pc=0
        self.ctx_entries={image.entry(n):n for n in ("BN_CTX_get","BN_CTX_start","BN_CTX_end","BN_CTX_free")}
        self.ctx_sites={image.entry("BN_MONT_CTX_set"),0x3a8970,0x3a8974,0x3a89d0,
                        0x3a89d4,0x3a8a28,0x3a8a2c,0x3a8a74}

    def alloc_range(self,a,n,write=False):
        super().alloc_range(a,n,write)
        if not write and n and any(lo<=a and a+n<=hi and flags&2 for lo,hi,flags,_ in self.image.segments):
            self.writable_reads.add((a,n))

    def observation(self,pc):
        if pc==self.image.entry("BN_MONT_CTX_set"):
            c,b,ctx=[self.get(f"x{i}") for i in range(3)]
            m=self.number(b)
            require(self.setup is None and m in (P,N) and self.load(b+8,4)==6,"unexpected input to setup")
            self.setup=(c,b,ctx,m,0)
            self.cuts["constructor"]+=1
            return
        c,b,ctx,m,inverse=self.setup
        low=m%B
        val=lambda r:self.number(self.get(r))
        if pc==0x3a8970:
            matched(val("x1")==B and val("x2")==low and self.get("x3")==ctx,"inverse operands")
            self.cuts["inverse_arguments"]+=1
        if pc==0x3a8974:
            inverse=val("x0")
            matched(inverse==pow(B,-1,low),"word inverse")
            self.setup=(c,b,ctx,m,inverse)
            self.cuts["inverse_result"]+=1
        if pc==0x3a89d0:
            matched(self.get("x0")==self.get("x2") and self.get("x1")==0 and self.get("x4")==ctx and
                    val("x2")==B*inverse-1 and val("x3")==low,"quotient operands")
            self.cuts["quotient_arguments"]+=1
        if pc==0x3a89d4:
            matched(self.get("x0")==1 and val("x21")==expected(m)["n0"],"correction word")
            self.cuts["quotient_result"]+=1
        if pc==0x3a8a28:
            matched(self.get("x0")==0 and self.get("x1")==self.get("x2")==c and self.get("x3")==c+24 and
                    self.get("x4")==ctx and val("x2")==R*R and self.load(c+8,4)==13 and val("x3")==m,
                    "radix square operands")
            self.cuts["remainder_arguments"]+=1
        if pc==0x3a8a2c:
            matched(self.get("x0")==1 and self.number(c)==R*R%m and self.load(c+8,4)==(5 if m==P else 6),
                    "radix square remainder")
            self.cuts["remainder_result"]+=1
        if pc==0x3a8a74:
            matched(record(self,c)==expected(m),"constructor fields")
            self.cuts["padded_result"]+=1
            self.setup=None

    def step(self,pc):
        if pc in self.returning:
            ctx=self.returning.pop(pc)
            p=self.get("x0")
            require(p and self.number(p)==0 and self.load(p+8,4)==0 and self.frames[ctx]>0,
                    "BN_CTX_get postcondition")
            cap=self.load(p+12,4)
            if (ctx,p) in self.gotten and cap:
                self.pool["reused_with_capacity"]+=1
            self.gotten[ctx,p]=cap
            self.pool["returned"]+=1
        if pc in self.ctx_entries:
            name=self.ctx_entries[pc];ctx=self.get("x0")
            if name=="BN_CTX_get":
                ret=self.get("x30");require(ret not in self.returning,"unexpected recursive scratch return")
                self.returning[ret]=ctx
            if name=="BN_CTX_start":
                self.frames[ctx]+=1
                self.pool["maximum_depth"]=max(self.pool["maximum_depth"],self.frames[ctx])
            if name=="BN_CTX_end":
                require(self.frames[ctx]>0,"underflow in BN_CTX frames");self.frames[ctx]-=1
            if name=="BN_CTX_free":
                require(self.frames[ctx]==0,"release inside temporary frame")
        if pc in self.ctx_sites:self.observation(pc)
        if pc in self.image.by_pc:
            self.symbol_entries[self.image.by_pc[pc][0]["symbol"]]+=1
        super().step(pc)

    def done(self):
        require(not self.returning and not any(self.frames.values()) and self.setup is None,"open temporary frame")
        require(self.pool["reused_with_capacity"]>0,"retained scratch backing never reused")
        require(len(self.cuts)==8 and len(set(self.cuts.values()))==1,"incomplete constructor accounting")


def check_copy(run,a,b,m):
    matched(a!=b and record(run,a)==expected(m) and record(run,b)==expected(m),"copied fields")
    matched(run.load(a)!=run.load(b) and run.load(a+24)!=run.load(b+24),"aliased storage")


def exercise(image,m,mutations=None):
    s=Audited(image)
    s.mutations.update(mutations or {})
    ctx=s.call("BN_CTX_new_ex",0)
    b=s.bn(m)
    old=None
    for _ in range(2):
        c=s.call("BN_MONT_CTX_new")
        require(s.call("BN_MONT_CTX_set",c,b,ctx)==1,"ordinary setup failed")
        clone=s.call("BN_MONT_CTX_new")
        require(s.call("BN_MONT_CTX_copy",clone,c)==clone,"ordinary copy failed")
        check_copy(s,c,clone,m)
        if old:check_copy(s,old,c,m)
        old=c
    s.call("BN_CTX_free",ctx,returns=False)
    s.done()
    return s


def public_generator(s):
    group,point,ctx=[s.get(f"x{i}") for i in range(3)]
    require(ctx and s.load(group)==s.load(point)==GROUP_METHOD,"method for generator")
    for off,value in ((64,P),(96,(P-3)*R%P),(104,CURVE_B*R%P),(128,R%P)):
        require(s.number(s.load(group+off))==value,"field for generator")
    require(record(s,s.load(group+120))==expected(P),"field context at generator check")
    for off,value in ((16,GX),(24,GY),(32,1)):
        require(s.number(s.load(point+off))==value*R%P,"encoded standard generator")
    require(s.load(point+40,4)==1 and (GY*GY-GX**3+3*GX-CURVE_B)%P==0,"generator is on curve")
    return 1


def group_fields(s,g):
    require(g and s.load(g)==GROUP_METHOD and s.load(g+32,4)==715,"wrong selected group")
    for off,m in ((120,P),(144,N)):
        matched(record(s,s.load(g+off))==expected(m),"group context fields")
    require(s.number(s.load(g+64))==P and s.number(s.load(g+16))==N and
            s.number(s.load(g+128))==R%P and s.number(s.load(g+96))==(P-3)*R%P and
            s.number(s.load(g+104))==CURVE_B*R%P and s.load(g+112,4)==1,"wrong group values")
    require(s.load(g+152,4)==0 and s.load(g+160)==0,"unexpected group precomputation")


def named(image):
    s=Audited(image)
    s.at[image.entry("EC_POINT_is_on_curve")]=public_generator
    g=s.call("EC_GROUP_new_by_curve_name",715);group_fields(s,g)
    other=s.call("EC_GROUP_dup",g);group_fields(s,other)
    # Same ordinary fresh key method and empty prior group as the protected
    # client's EC_KEY_new; unneeded public-key and engine data stay zero.
    key=s.allocate(104,True);s.store(key,KEY_METHOD)
    require(s.call("EC_KEY_set_group",key,g)==1,"ordinary key attachment")
    attached=s.call("EC_KEY_get0_group",key);group_fields(s,attached)
    for a,b in ((g,other),(g,attached),(other,attached)):
        for off,m in ((120,P),(144,N)):
            check_copy(s,s.load(a+off),s.load(b+off),m)
    s.done()
    return s
