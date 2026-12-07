"""The selected BN_CTX_get marks a failed pool growth and honors both sticky flags."""
from triton import MemoryAccess
import native_add as add
from width import Counterexample


def check(sym,flags,changes=None):
    start,body=sym["BN_CTX_get"]
    code={start+i:body[i:i+4] for i in range(0,len(body),4)}
    if changes:code.update(changes)
    m=add.PointMachine(code)
    saved=[m.reg(f"x{i}",0x550000+8*i,True) for i in range(19,30)]
    marked=flags=="allocation"
    a=m.mem(add.CTX+52,4,int(flags=="frame"),"frame_error")
    b=m.mem(add.CTX+56,4,int(flags=="pool"),"pool_error")
    m.domain.extend([a!=0 if flags=="frame" else a==0,b!=0 if flags=="pool" else b==0])
    if marked:
        size=m.mem(add.CTX+24,4,16,"used")
        cap=m.mem(add.CTX+28,4,16,"capacity")
        m.domain.append(size==cap)
        m.mem(add.CTX+60,4,0,"context_flags")
    allocated=reported=0
    for n in range(2):
        m.reg("x0",add.CTX);m.reg("sp",add.STACK);m.reg("x30",add.RETURN);m.start(start)
        while (pc:=m.reg("pc").evaluate())!=add.RETURN:
            if m.steps>110:raise Counterexample("scratch failure did not return")
            m.check(m.reg("pc")==pc)
            if pc==sym["CRYPTO_malloc"][0]:
                if n or not marked:raise Counterexample("retried exhausted allocation")
                m.check(m.reg("x0")==400)
                m.skip(m.reg("x30").evaluate(),0);allocated+=1
            elif pc in [sym[name][0] for name in ("ERR_new","ERR_set_debug","ERR_set_error")]:
                if n or not marked:raise Counterexample("emitted repeated pool error")
                m.skip(m.reg("x30").evaluate(),0);reported+=1
            else:
                if pc not in code:raise Counterexample("escaped failed scratch path")
                m.step(pc)
        m.check(m.reg("x0")==0,m.reg("sp")==add.STACK,m.reg("pc")==add.RETURN,
                *(m.reg(f"x{i}")==v for i,v in enumerate(saved,19)))
        if marked:
            m.check(m.t.getMemoryAst(MemoryAccess(add.CTX+56,4))==1)
        if len(m.public_io):m.check(*m.public_io)
    if (allocated,reported)!=((1,3) if marked else (0,0)):
        raise Counterexample("different pool failure reporting")
    return m.steps
