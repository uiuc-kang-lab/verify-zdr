"""Symbolically execute the linked private draw and its provider selector."""
from execution import Run, STOP, FREE, FREE_IMPL, CRYPTO_FREE, require
from native import cell, put, registers, preserved

RANGE_CALL, RANGE_RETURN = 0x3ac9d4, 0x3ac9f4
PRIVATE, IMPORT, ALLOCATE = 0x445584, 0x3a690c, 0x4296d4
FILENAME = 0x21a625
DEFAULT_METHOD = 0x607dd8


def draw(image, outcome):
    """Start at the original range call, keeping the saved destination and context."""
    x = Run(image, RANGE_CALL, 160)
    s = x.s
    dest = x.object("range_destination", 0x51001000, 24, False)
    ctx = x.object("bn_context", 0x51002000, 72, False)
    buf = x.object("temporary_48", 0x51003000, 48, live=False)
    s.domain.append((buf & 7) == 0)
    libctx = s.symbol("bn_context_libctx_or_null", 0x21101000)
    x.init(ctx+64, libctx)
    for reg, val in dict(x19=ctx, x20=dest, x21=0, x23=2, x24=384).items():
        put(s, reg, val)
    saved = preserved(s)
    x.actual_default(FREE_IMPL, CRYPTO_FREE)
    success = outcome == "success"
    rng_ok = success or outcome == "import failure"
    status = s.symbol("private_rng_signed_int", 1 if rng_ok else 0xffffffff, 32)
    s.domain.append(s.a.bvsgt(status, s.bv(0, 32)) if rng_ok else s.a.bvsle(status, s.bv(0, 32)))
    raw = [s.symbol(f"provider_buffer_on_return_{i}", (37*i+0xd7)%256, 8) for i in range(48)]
    events = []
    for _ in range(220):
        pc = s.word("pc").evaluate()
        if pc == RANGE_RETURN:
            break
        if pc == ALLOCATE:
            registers(s, pc=pc, x0=48, x1=FILENAME, x2=45)
            events.append("allocate")
            if outcome != "allocation failure":
                x.live.add("temporary_48")
            x.returned(0x3ac694, 0 if outcome == "allocation failure" else buf)
        elif pc == PRIVATE:
            registers(s, pc=pc, x0=libctx, x1=buf, x2=48, x3=0)
            events.append("private")
            for i,b in enumerate(raw):
                x.init(buf+i,b)
            x.returned(0x3ac6b4, s.a.zx(32, status))
        elif pc == IMPORT:
            require(rng_ok,"import after unsuccessful private reply")
            registers(s, pc=pc, x0=buf, x1=48, x2=dest)
            for i,b in enumerate(raw):
                s.add("original provider octet at import", cell(s,buf+i), b)
            events.append("import")
            x.returned(0x3ac804, dest if success else 0)
        elif pc == FREE:
            registers(s, pc=pc, x0=buf)
            for i in range(48):
                s.add("cleared octet before ordinary free", cell(s,buf+i), 0)
            events.append("free")
            x.live.remove("temporary_48")
            x.returned(0x3ac824)
        else:
            x.step(pc)
    registers(s, pc=RANGE_RETURN, sp=x.sp, x0=int(success), **saved)
    expected = ["allocate"]
    if outcome != "allocation failure":
        expected += ["private"] + (["import"] if rng_ok else []) + ["free"]
    require(events == expected, "private draw call order")
    s.discharged()
    return dict(steps=len(s.steps), symbolic_claims=len(s.claims), events=events, status=int(success))


def provider(image, method, route):
    """Each table choice supplies a callback or dispatches into the built-in DRBG."""
    x = Run(image, PRIVATE, 64)
    s = x.s
    libctx = s.symbol("library_context_or_null", 0x21101000)
    buf = x.object("provider_output", 0x51002000, 48)
    rng_data = x.object("random_context_data", 0x51003000, 32, False)
    legacy = x.object("legacy_method", 0x51004000, 48, False)
    provider_handle = x.object("registered_provider", 0x51005000, 8, False)
    drbg = x.object("private_drbg", 0x51006000, 8, False)
    # The non-null legacy dispatch target is arbitrary. We stop before its first
    # instruction; the architectural branch must equal this loaded pointer.
    callback = s.symbol("legacy_bytes_callback", 0x75101000)
    s.domain.append(callback != 0)
    x.init(legacy+8, callback if route == "legacy bytes" else s.bv(0))
    x.init(rng_data+24, provider_handle if route == "registered provider" else s.bv(0))
    for reg,val in dict(x0=libctx, x1=buf, x2=48, x3=0).items():
        put(s,reg,val)
    api = {"legacy bytes":callback, "registered provider":s.bv(0x432664),
           "built-in DRBG":s.bv(0x444eac)}.get(route,x.lr)
    expected_calls = ["method"]
    if method != "legacy":
        expected_calls.append("context")
        if route in ("built-in DRBG", "absent DRBG"):
            expected_calls.append("DRBG")
    elif route == "absent callback":
        expected_calls += ["new error","error location","error value"]
    calls = []
    for _ in range(90):
        pc = s.word("pc").evaluate()
        if pc == api.evaluate():
            break
        if pc == 0x445498:
            registers(s, pc=pc)
            calls.append("method")
            m = {"null":0, "ordinary":DEFAULT_METHOD, "legacy":legacy}[method]
            x.returned(0x4455ac,m)
        elif pc == 0x4205e0:
            registers(s, pc=pc, x0=libctx, x1=5)
            calls.append("context")
            x.returned(0x4455fc,0 if route == "absent context" else rng_data)
        elif pc == 0x4456d0:
            registers(s, pc=pc, x0=libctx, x1=rng_data)
            calls.append("DRBG")
            x.returned(0x44565c,0 if route == "absent DRBG" else drbg)
        elif pc in (0x3e9cec,0x3e9de0,0x3e9ee0):
            registers(s,pc=pc)
            name,site = {0x3e9cec:("new error",0x445690),0x3e9de0:("error location",0x4456a8),
                         0x3e9ee0:("error value",0x4456b8)}[pc]
            calls.append(name)
            x.returned(site)
        else:
            x.step(pc)
    regs = {"legacy bytes":dict(x0=buf,x1=48,x30=x.lr),
            "registered provider":dict(x0=provider_handle,x1=1,x2=buf,x3=48,x4=0,x30=x.lr),
            "built-in DRBG":dict(x0=drbg,x1=buf,x2=48,x3=0,x4=0,x5=0,x6=0,x30=x.lr)}.get(
                route, dict(x0=0xffffffff if route=="absent callback" else 0))
    if route=="absent callback":
        # OpenSSL returns a C int. Only W0 has a specified result.
        regs.pop("x0")
        s.add("missing method returns -1",s.a.extract(31,0,s.word("x0")),0xffffffff)
    registers(s,pc=api,sp=x.sp,**x.saved,**regs)
    require(calls == expected_calls, "provider selector call order")
    s.discharged()
    return dict(steps=len(s.steps), symbolic_claims=len(s.claims), calls=calls)


def range_step(image, branch):
    """One native transition from the returning draw, for any occupied retry count."""
    x=Run(image,RANGE_RETURN,16)
    s=x.s
    dest=x.object("lambda",0x51002000,24)
    prime=x.object("prime",0x51003000,24,False)
    k=s.symbol("previous_over_range",99 if branch=="exhausted" else 71,32)
    a=s.a
    success=branch!="failed"
    allowed=s.bv(99 if branch=="failed" else 98,32)
    s.domain.append(k==99 if branch=="exhausted" else a.bvule(k,allowed))
    count=a.zx(32,k-s.bv(100,32))
    put(s,"x25",count);put(s,"x0",int(success));put(s,"x20",dest);put(s,"x22",prime)
    stop={"failed":0x3ac974,"exhausted":0x3aca1c,"over range":RANGE_CALL,
          "below prime":0x3ac974}[branch]
    compared=0
    for _ in range(30):
        pc=s.word("pc").evaluate()
        if pc==stop:break
        if pc==0x3a70b8:
            require(branch in ("over range","below prime"),"comparison after failed or exhausted draw")
            registers(s,pc=pc,x0=dest,x1=prime)
            v=s.symbol("signed_comparator_result",0 if branch=="over range" else 0xffffffff,32)
            s.domain.append(a.bvsge(v,s.bv(0,32)) if branch=="over range" else a.bvslt(v,s.bv(0,32)))
            x.returned(0x3aca0c,a.zx(32,v))
            compared+=1
        else:x.step(pc)
    registers(s,pc=stop,x20=dest,x22=prime,x25=a.zx(32,k-s.bv(99 if success else 100,32)))
    if branch in ("below prime","failed"):registers(s,x0=int(success))
    require(compared==int(branch in ("over range","below prime")),"actual comparison order")
    s.discharged()
    return dict(cut=hex(stop),comparison_calls=compared,symbolic_claims=len(s.claims))
