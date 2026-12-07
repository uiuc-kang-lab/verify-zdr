"""Symbolic transfer from the linked Linux realtime operation to the approval register."""

CALLER = 0x39ac10
AUTH_NOW = 0x3a723c
COUNT = 0x39ac34
REJECT = 0x39af60
CLOCK = 0x5aa838
VDSO_SLOT = 0x643cd8
NEG_TAG = 0x2013c0
NSEC = 10**9
USEC = 10**6
MUTABLE = {"pc", "sp", "n", "z", "c", "v", "xzr", *(f"x{n}" for n in range(31)),
           "q0", "q1"}

# Exactly the local ranges needed in the ordinary successful call and the
# pre-1970 rejection, including the original Rust duration-subtract recursion.
CODE = {
    "approval_call_and_time_save": (CALLER, COUNT - CALLER),
    "NativeVerifier_now": (AUTH_NOW, 64),
    "std_SystemTime_now": (0x571580, 8),
    "std_SystemTime_duration_since": (0x571530, 80),
    "std_Timespec_now": (0x56f464, 272),
    "std_Timespec_sub_timespec": (0x56f374, 240),
    "musl_clock_gettime": (CLOCK, 156),
    "musl_syscall_ret": (0x59ae08, 60),
}


def run(raw, source, date_class):
    from triton import MemoryAccess
    from response_loops import Slice

    s = Slice(raw, CALLER)
    a = s.a
    frame = s.region("owned_stack", 0x55000000, 0x400).pointer
    initial_sp = frame + s.bv(0x380)
    s.reg(s.r.sp, initial_sp)
    s.domain.append(a.equal(initial_sp & s.bv(15), s.bv(0)))
    provider = s.symbol("authority", 0x57000000)
    s.reg(s.r.x0, provider)
    before = {}
    # A successful external operation is allowed to return any normalized
    # seconds/fraction pair in the specified class, independent of our witness.
    seconds = s.symbol("seconds64", (2**64 - 7) if date_class == "negative" else 0x6555FFFF)
    fraction = s.symbol("fraction64", 23023)
    us = source.endswith("gettimeofday")
    s.domain.append(a.bvult(fraction, s.bv(USEC if us else NSEC)))
    neg = a.bvslt(seconds, s.bv(0))
    s.domain.append(neg if date_class == "negative" else a.lnot(neg))
    nonzero = source.startswith("vdso")
    dispatch = s.symbol("extern_function_address", 0x62008200 if nonzero else 0)
    s.domain.append(a.distinct(dispatch,s.bv(0)) if nonzero else a.equal(dispatch,s.bv(0)))
    s.mem(VDSO_SLOT, dispatch)
    s.t.setConcreteMemoryAreaValue(NEG_TAG, s.static(NEG_TAG,16,4))
    if s.static(NEG_TAG,16,4) != bytes([1])+bytes(15):
        raise ValueError("changed duration-error tag")
    responses = []
    syscall_counts = []
    live = {}
    # One successful path may call musl's runtime function table and then
    # fall back. The returned external call obeys AAPCS, the kernel preserves
    # nonvolatile user state. Each may clobber all caller-saved scratch state.
    def reply(pc, rc, writes_pair, hook):
        if writes_pair:
            target = live["time_buffer"]
        link = s.word("x30")
        s.havoc(hook + "_" + str(len(responses)))
        s.reg(s.r.x30, link)
        s.reg(s.r.x0, rc)
        s.reg(s.r.pc, pc)
        if writes_pair:
            s.mem(target.evaluate(), seconds)
            s.mem((target+s.bv(8)).evaluate(), fraction)
        responses.append(hook)

    while s.word("pc").evaluate() not in (COUNT,REJECT):
        pc = s.word("pc").evaluate()
        if len(s.steps)>230:
            raise ValueError("unbounded control flow")
        if pc==dispatch.evaluate() and nonzero:
            s.add("actual vDSO-table target", s.word("pc"), dispatch)
            s.add("vDSO takes CLOCK_REALTIME", s.word("x0"), 0)
            s.add("vDSO takes timespec destination", s.word("x1"), live["time_buffer"])
            s.add("vDSO resume address", s.word("x30"), 0x5aa85c)
            ok = source=="vdso"
            rc = s.bv(0) if ok else s.symbol("vdso_status",2**64-38)
            if not ok:
                w=a.extract(31,0,rc)
                s.domain.extend([a.distinct(w,s.bv(0,32)),a.distinct(w,s.bv(2**32-22,32))])
            reply(s.bv(0x5aa85c),rc,ok,"vdso")
            continue
        if pc in (0x5aa874,0x5aa894):
            s.add("actual SVC address",s.word("pc"),pc)
            if s.static(pc,4,5)!=bytes.fromhex("010000d4"):
                raise ValueError("different Linux SVC encoding")
            s.steps.append(pc)
            if pc==0x5aa874:
                s.add("Linux clock_gettime number",s.word("x8"),113)
                s.add("Linux clock_gettime clockid",s.word("x0"),0)
                s.add("Linux clock_gettime destination",s.word("x1"),live["time_buffer"])
                reply(s.bv(pc+4),s.bv(2**64-38 if us else 0),not us,"clock_gettime")
                syscall_counts.append(113)
            else:
                if not us:raise ValueError("unexpected gettimeofday")
                s.add("Linux gettimeofday number",s.word("x8"),169)
                s.add("Linux gettimeofday destination",s.word("x0"),live["time_buffer"])
                s.add("Linux gettimeofday timezone",s.word("x1"),0)
                # These are the post-SVC contents of the timeval. Their time
                # meaning requires a successful provider. Musl ignores X0 here.
                fallback_status=s.symbol("fallback_return",0)
                reply(s.bv(pc+4),fallback_status,True,"gettimeofday")
                syscall_counts.append(169)
            continue
        if not any(lo<=pc<lo+size for lo,size in CODE.values()):
            raise ValueError(f"unproved local call at {pc:#x}")
        if pc==0x39ac24:
            before = {n:s.word(f"x{n}") for n in range(19,30)}
        if pc==AUTH_NOW:
            s.add("clock call on original authority", s.word("x0"),provider+s.bv(16))
            s.add("return to approval",s.word("x30"),0x39ac28)
        if pc==CLOCK:
            s.add("musl takes CLOCK_REALTIME",s.word("x0"),0)
            # 64 bytes in NativeVerifier::now + 48 bytes in Timespec::now.
            live["time_buffer"]=initial_sp-s.bv(112)
            s.add("Rust timespec at its actual stack slot",s.word("x1"),live["time_buffer"])
        if pc==0x56f47c:
            s.add("musl ordinary success",s.word("x0"),0)
            s.add("Rust begins at original time-buffer base",s.word("sp"),live["time_buffer"])
        if pc==0x3a724c:
            s.add("seconds returned by std",s.word("x0"),seconds)
            nanos=fraction*s.bv(1000) if us else fraction
            s.add("normalized nanoseconds returned by std",s.word("x1"),nanos)
        if pc==0x56f374 and "duration" not in live:
            s.add("subtraction destination",s.word("x0"),initial_sp-s.bv(128))
            nowp,epoch=s.word("x1"),s.word("x2")
            s.add("original sampled seconds in subtraction",
                  s.t.getMemoryAst(MemoryAccess(nowp.evaluate(),8)),seconds)
            s.add("epoch seconds",s.t.getMemoryAst(MemoryAccess(epoch.evaluate(),8)),0)
            s.add("epoch nanoseconds",s.t.getMemoryAst(MemoryAccess((epoch+s.bv(8)).evaluate(),4)),0)
            live["duration"]=True
        if pc==0x39ac28:
            s.add("Option presence is exactly nonnegative",s.word("x0"),
                  a.ite(neg,s.bv(0),s.bv(1)))
            if date_class=="nonnegative":s.add("approved integer is source seconds",s.word("x1"),seconds)
            s.add("restored application stack pointer",s.word("sp"),initial_sp)
            for n,val in before.items():s.add("time callee restored caller register",s.word(f"x{n}"),val)

        if pc==0x56f3c4:
            # Triton 1.0 does not implement this alias. Decode CSINV X12,XZR,XZR,HS
            # at this exact word. XZR when C==1, bitwise NOT XZR otherwise.
            if s.static(pc,4,5)!=bytes.fromhex("ec239fda"):
                raise ValueError("different CSINV operand/condition")
            s.add("CSINV instruction address",s.word("pc"),pc)
            s.reg(s.r.x12,a.ite(a.equal(s.word("c"),s.bv(1,1)),s.bv(0),s.bv(2**64-1)))
            s.reg(s.r.pc,s.bv(pc+4));s.steps.append(pc)
            continue
        ins=s.step(pc,MUTABLE)
        for writing, accesses in [(False,ins.getLoadAccess()),(True,ins.getStoreAccess())]:
            for mem,_ in accesses:
                address,width=mem.getAddress(),mem.getSize()
                base=frame.evaluate()
                if base<=address and address+width<=base+0x400:
                    if writing and address+width>initial_sp.evaluate():
                        raise ValueError("clock path wrote into approval caller frame")
                    expected=frame+s.bv(address-base)
                elif (address,width) in ((VDSO_SLOT,8),(NEG_TAG,16)) and not writing:
                    expected=s.bv(address)
                else:
                    raise ValueError(f"unowned access at {pc:#x}: {address:#x}+{width}")
                s.add("exact symbolic memory address",mem.getLeaAst(),expected)
    target=COUNT if date_class=="nonnegative" else REJECT
    s.add("application successor",s.word("pc"),target)
    if date_class=="nonnegative":s.add("time retained by original approval code",s.word("x27"),seconds)
    want={"vdso":["vdso"],"syscall":["clock_gettime"],"vdso_then_syscall":["vdso","clock_gettime"],
          "gettimeofday":["clock_gettime","gettimeofday"],
          "vdso_then_gettimeofday":["vdso","clock_gettime","gettimeofday"]}[source]
    if responses!=want or responses.count("clock_gettime")>1 or "duration" not in live:
        raise ValueError("different ordinary clock-provider route")
    s.discharged()
    return {"instructions":len(s.steps),"symbolic_obligations":len(s.claims),
            "provider_calls":responses,"linux_syscalls":syscall_counts,"next_pc":hex(target)}

def error_cuts(raw, invalid_fraction):
    """From a musl return, prove the distinct original Rust failure edges."""
    from response_loops import Slice

    s=Slice(raw,0x56f47c)
    a=s.a
    stack=s.region("timespec_frame",0x55000000,48).pointer
    s.reg(s.r.sp,stack)
    s.domain.append(a.equal(stack&s.bv(15),s.bv(0)))
    fraction=s.symbol("returned_nsec",10**9)
    s.mem((stack+s.bv(8)).evaluate(),fraction)
    s.reg(s.r.x0,s.bv(0 if invalid_fraction else 2**64-1))
    if invalid_fraction:s.domain.append(a.bvuge(fraction,s.bv(NSEC)))
    ops=[0x56f47c,0x56f480]
    if invalid_fraction:ops.extend(range(0x56f484,0x56f498,4))
    for pc in ops:
        ins=s.step(pc,MUTABLE)
        if ins.getStoreAccess():raise ValueError("unexpected error-guard store")
        reads=ins.getLoadAccess()
        if pc==0x56f484:
            if len(reads)!=1 or reads[0][0].getSize()!=8:raise ValueError("wrong nsec load")
            s.add("validity guard reads returned fraction",reads[0][0].getLeaAst(),stack+s.bv(8))
        elif reads:raise ValueError("unexpected error-guard load")
    target=0x56f4ac if invalid_fraction else 0x56f4e0
    s.add("ordinary time path diverts to actual error handler",s.word("pc"),target)
    if invalid_fraction:s.add("checked out-of-domain fraction",s.word("x1"),fraction)
    s.discharged()
    return {"next_pc":hex(target),"instructions":len(s.steps),"symbolic_obligations":len(s.claims)}
