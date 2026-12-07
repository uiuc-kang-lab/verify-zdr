"""Execute the selected EVP_RAND and its concrete CTR dispatch on a 48-byte request."""
from execution import ERR_NEW, ERR_DEBUG, ERR_SET, Run, require
from native import cell, put, registers

EVP, GET_PARAMS, GENERATE = 0x444eac, 0x4f0db4, 0x4ef4cc
DISPATCH = 0x5e68f8
MAX_REQUEST = 0x216e8f
TABLE = {5: (0x50, 0x4f0d20), 9:(0x70, 0x4ef3d4),
         10:(0x78, 0x4ef3dc), 15:(0xa0, GET_PARAMS)}


def wrapper(image, route):
    x = Run(image, EVP, 256)
    s = x.s
    ctx = x.object("private_evp_rand", 0x51002000, 16, False)
    method = x.object("selected_ctr_method", 0x51003000, 168, False)
    private = x.object("provider_private_state", 0x51004000, 8)
    buf = x.object("caller_48_bytes", 0x51005000, 48)
    x.init(ctx, method)
    x.init(ctx+8, private)
    # Check static OpenSSL dispatch IDs against the four callback pointers
    # required in the live, constructed EVP_RAND method.
    raw = s.static(DISPATCH, 272, 6)
    entries = [(int.from_bytes(raw[i:i+4], "little"),int.from_bytes(raw[i+8:i+16], "little"))
               for i in range(0,len(raw),16)]
    for identifier,(offset,ptr) in TABLE.items():
        require([v for n,v in entries if n==identifier]==[ptr], "original CTR registration")
        x.init(method+offset, s.bv(ptr))
    require(s.static(MAX_REQUEST,12,4)==b"max_request\0", "original parameter name")
    const = int.from_bytes(s.static(0x201650,16,4),"little")
    x.global_at(0x201650,16,s.bv(const,128))
    for name, value in dict(x0=ctx,x1=buf,x2=48,x3=0,x4=0,x5=0,x6=0).items():
        put(s, name, value)
    bound = s.symbol("advertised_maximum", 65536)
    s.domain.append(s.a.bvuge(bound, s.bv(48)))
    reported = s.symbol("successful_parameter_status", 1, 32)
    generated = s.symbol("successful_generator_status", 1, 32)
    s.domain.extend([reported!=0, generated!=0])
    octets=[s.symbol("provider_output_"+str(j),(13*j+17)%256,8) for j in range(48)]
    visited=[]
    for _ in range(170):
        pc=s.word("pc").evaluate()
        if pc==x.lr.evaluate(): break
        if pc==GET_PARAMS:
            params=x.sp-256
            location=params+104
            registers(s,pc=GET_PARAMS,x0=private,x1=params,x30=0x444fc4)
            for off,width,value in ((0,8,MAX_REQUEST),(8,4,2),(16,8,location),(24,8,8),
                                    (32,8,2**64-1),(40,8,0),(48,8,0),(56,8,0),(64,8,0),(72,8,0)):
                s.add("actual max_request parameter or terminator",cell(s,params+off,width),value)
            s.add("initial maximum storage",cell(s,location,8),0)
            x.init(location, s.bv(0) if route=="zero maximum" else bound)
            x.returned(0x444fc4,s.a.zx(32,reported) if route!="parameter failure" else 0)
            visited.append("max_request")
        elif pc==GENERATE:
            registers(s,pc=GENERATE,x0=private,x1=buf,x2=48,x3=0,x4=0,x5=0,x6=0,x30=0x445008)
            for j,b in enumerate(octets):x.init(buf+j,b)
            x.returned(0x445008,0 if route=="generator failure" else s.a.zx(32,generated))
            visited.append("generate")
        elif pc in (ERR_NEW,ERR_DEBUG,ERR_SET):
            at={ERR_NEW:0x44506c,ERR_DEBUG:0x445084,ERR_SET:0x445094}[pc]
            registers(s,pc=pc,x30=at)
            x.returned(at)
            visited.append({ERR_NEW:"new",ERR_DEBUG:"location",ERR_SET:"reason"}[pc])
        else:
            x.step(pc)
    success=route=="success"
    registers(s,pc=x.lr,sp=x.sp,x0=int(success),**x.saved)
    if success:
        for j,b in enumerate(octets):
            s.add("unchanged private provider reply",cell(s,buf+j,1),b)
    expected=["max_request"]+(["generate"] if route in ("success","generator failure") else [])
    if not success:expected+=["new","location","reason"]
    require(visited==expected,"provider call sequence")
    require(s.steps.count(0x4ef3d4)==s.steps.count(0x4ef3dc)==1,"original lock and unlock")
    s.discharged()
    return dict(calls=visited,steps=len(s.steps),claims=len(s.claims),private_status=int(success))
