"""CRYPTO_zalloc at the three constructor sizes, including both musl clearing routes."""
from execution import Run,require
from native import put,registers,cell


def run(raw,n,residue,zva,customized):
    x=Run(raw,0x402ee0 if n==192 else 0x429784,96);s=x.s
    buf=x.object("fresh aligned malloc result",0x51002000+residue,n,live=False)
    s.domain.append((buf&63)==residue)
    require(residue in (0,16,32,48) and n in (176,192,288),"different allocator shape")
    cap=s.symbol("actual DCZID_EL0",4 if zva else 16)
    s.domain.append((cap&31)==4 if zva else (cap&31)!=4)
    flag=s.symbol("allocator customization byte",0xa1 if customized else 0xa0,8)
    s.domain.append((flag&1)==int(customized))
    x.actual_default(0x607db8,0x4296d4);x.actual_default(0x5f36f8,0x4296d4);x.global_at(0x6098e8,1,flag,True)
    if n!=192:put(s,"x0",n)
    zeroed=[];observed=[]
    for _ in range(135):
        pc=s.word("pc").evaluate()
        if pc==x.lr.evaluate():break
        if pc==0x560b5c:
            registers(s,x0=n);x.live.add("fresh aligned malloc result")
            observed.append("malloc");x.returned(0x429824,buf)
        elif pc==0x56c518:
            require(s.static(pc,4,5).hex()=="e5003bd5","changed MRS X5, DCZID_EL0")
            registers(s,pc=pc);put(s,"x5",cap);put(s,"pc",pc+4);s.steps.append(pc)
        elif pc==0x56c544:
            require(s.static(pc,4,5).hex()=="23740bd5","changed DC ZVA, X3")
            address=s.word("x3");offset=address.evaluate()-buf.evaluate()
            require(zva and 0<=offset and offset+64<=n,"DC ZVA footprint outside fresh object")
            s.add("exact clear block address",address,buf+offset);s.add("aligned cache line",address&63,0)
            registers(s,pc=pc)
            for j in range(0,64,16):x.init(address+j,s.bv(0,128))
            put(s,"pc",pc+4);s.steps.append(pc);zeroed.append(offset)
        else:x.step(pc)
    registers(s,pc=x.lr,x0=buf,sp=x.sp,**x.saved)
    require(observed==["malloc"],"wrong underlying allocator")
    for i in range(n):
        require(buf.evaluate()+i in x.initialized,"untouched allocator byte")
        want=255 if n==192 and 108<=i<112 else 0
        s.add("returned EVP/default zero allocation",cell(s,buf+i,1),want)
    s.discharged()
    return dict(instructions=len(s.steps),claims=len(s.claims),zva_offsets=zeroed)
