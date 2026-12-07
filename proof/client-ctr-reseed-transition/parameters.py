"""Read the actual typed parent parameter at the concrete lock/query/unlock slots."""
from execution import ERR_NEW,ERR_DEBUG,ERR_SET,Run,require
from native import cell,put,registers
from entropy import GET_STRENGTH,LOCK,UNLOCK
from guard import PARENT_COUNT

GET_PARAMS=0x4f0db4
UINT_LAYOUT=0x2017e0


def query(image,which,ok):
    epoch=which=="reseed_counter"
    x=Run(image,PARENT_COUNT if epoch else GET_STRENGTH,128 if epoch else 112)
    s=x.s
    child=x.object("child",0x51002000,256)
    parent=x.object("selected_parent",0x51004000,256)
    output=x.object("strength_result",0x51006000,4)
    sampled=s.symbol("value_reported_by_parent",251,32)
    for off,value in ((0x30,parent),(0x40,s.bv(LOCK)),(0x48,s.bv(UNLOCK)),(0x50,s.bv(GET_PARAMS))):
        x.init(child+off,value)
    put(s,"x0",child)
    put(s,"x1",output)
    result=x.stack+12 if epoch else output
    params=x.stack+16 if epoch else x.stack
    string=0x2071eb if epoch else 0x202cd0
    require(s.static(string,len(which)+1,4)==which.encode()+b"\0","different parent parameter name")
    word=s.static(UINT_LAYOUT,16,4)
    x.global_at(UINT_LAYOUT,16,s.bv(int.from_bytes(word,"little"),128))
    slot=s.static(0x5e68f8,272,6)
    table={int.from_bytes(slot[i:i+4],"little"):int.from_bytes(slot[i+8:i+16],"little") for i in range(0,len(slot),16)}
    require([table[i] for i in (9,10,15)]==[LOCK,UNLOCK,GET_PARAMS],"different parent query dispatch")
    calls=[]
    for _ in range(110):
        pc=s.word("pc").evaluate()
        if pc==x.lr.evaluate():break
        if pc==GET_PARAMS:
            registers(s,x0=parent,x1=params)
            for off,width,value in ((0,8,string),(8,4,2),(16,8,result),(24,8,4),(32,8,(1<<64)-1),
                                    (40,8,0),(48,8,0),(56,8,0),(64,8,0),(72,8,0)):
                s.add("original one-u32 descriptor and terminator",cell(s,params+off,width),value)
            # Even on a failed query the provider could have written a value:
            # the epoch caller explicitly replaces it with zero.
            x.init(result,sampled)
            x.returned(0x4f03ec if epoch else 0x4f07d0,int(ok));calls.append("parameter")
        elif pc in (ERR_NEW,ERR_DEBUG,ERR_SET):
            if pc==ERR_SET:registers(s,x0=57,x1=199,x2=0)
            x.returned({ERR_NEW:0x4f0818,ERR_DEBUG:0x4f0830,ERR_SET:0x4f0840}[pc])
        else:
            if pc in (LOCK,UNLOCK):
                registers(s,x0=parent);calls.append("lock" if pc==LOCK else "unlock")
            x.step(pc)
    registers(s,pc=x.lr,sp=x.sp,**x.saved)
    if epoch:s.add("returned parent epoch zeroed on failure",s.word("x0"),s.a.zx(32,sampled) if ok else 0)
    else:
        registers(s,x0=int(ok))
        if ok:s.add("returned parent strength",cell(s,output,4),sampled)
    require(calls==["lock","parameter","unlock"],"parent query call sequence")
    s.discharged()
    return {"name":which,"status":int(ok),"calls":calls,"instructions":len(s.steps),"claims":len(s.claims)}
