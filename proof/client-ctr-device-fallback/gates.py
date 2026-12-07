"""The linked OpenSSL readiness decision for partial primary pools."""
from execution import Run, require
from native import registers, put, cell

COLD, ADMITTED, BLOCKED = 0x4f7de0, 0x4f7f90, 0x4f81a4
FLAG, SHM = 0x60bd58, 0x60bd60
PATHS=("/dev/urandom","/dev/random","/dev/hwrng","/dev/srandom")
TABLE, FDS=0x3058d8,0x60bcb8

def path_table(s):
    result=[]
    for i,name in enumerate(PATHS):
        relative=s.static(TABLE+i*4,4,4)
        addr=TABLE+int.from_bytes(relative,"little",signed=True)
        require(s.static(addr,len(name)+1,4)==name.encode()+b"\0","different selected device path")
        result.append(addr)
    return result

def interior(raw, pc):
    x=Run(raw,pc,992)
    sp=x.stack+288
    put(x.s,"sp",sp)
    put(x.s,"x29",sp+544)
    return x,sp

def version(raw,cls,dot):
    x,sp=interior(raw,0x4f7df0)
    s=x.s
    major=s.symbol("parsed release major",{"old":3,"four early":4,"four late":4,"new":6}[cls],32)
    minor=s.symbol("parsed release minor",8 if cls=="four late" else 7,32)
    if cls=="old":s.domain.append(s.a.bvslt(major,s.bv(4,32)))
    elif cls=="new":s.domain.append(s.a.bvsgt(major,s.bv(4,32)))
    else:s.domain.append(major==4)
    if cls=="four early":s.domain.append(s.a.bvslt(minor,s.bv(8,32)))
    if cls=="four late":s.domain.append(s.a.bvsge(minor,s.bv(8,32)))
    # These are signed atoi results. Inputs and NUL-terminated release storage
    # come from the host uname and musl parsing contracts.
    release=sp+8+130
    dot_offset=s.symbol("location of first dot",1)
    s.domain.append(s.a.bvult(dot_offset,s.bv(64)))
    for _ in range(115):
        pc=s.word("pc").evaluate()
        if pc in (0x4f7e94,BLOCKED):break
        if pc==0x560574:
            registers(s,x0=114,x1=1,x2=0)
            x.returned(0x4f7e04,0xffffffffffffffff)
        elif pc==0x563308:
            registers(s,x0=sp+8)
            x.returned(0x4f7e48,0)
        elif pc==0x56bb24:
            m=s.word("x30").evaluate()==0x4f7e54
            registers(s,x0=release if m else release+dot_offset+1)
            x.returned(0x4f7e54 if m else 0x4f7e70,s.a.zx(32,major if m else minor))
        elif pc==0x56c7a4:
            registers(s,x0=release,x1=46)
            x.returned(0x4f7e64,release+dot_offset if dot else 0)
        else:x.step(pc)
    rejected=cls=="new" or cls=="four late" and dot
    registers(s,pc=BLOCKED if rejected else 0x4f7e94)
    s.discharged()
    return dict(instructions=len(s.steps),claims=len(s.claims),version_rejects_device_route=rejected)

def ready(raw,case):
    """Check cached, IPC, failed uname and legacy readiness cuts; fd values are symbolic."""
    x,sp=interior(raw,COLD)
    s=x.s
    flag=1 if case=="already ready" else 0
    x.global_at(FLAG,1,s.bv(flag,8),True)
    x.global_at(SHM,8,s.bv(0),True)
    fd=s.symbol("blocking readiness fd",1030 if "read" in case else 8,32)
    s.domain.append(s.a.bvsge(fd,s.bv(0,32)))
    if "read" in case:s.domain.append(s.a.bvuge(fd,s.bv(1024,32)))
    err=x.object("thread errno",0x51008000,4)
    x.init(err,s.bv(4,32))
    calls=[]
    existing=case in ("marker attached","marker attachment refused")
    for _ in range(190):
        pc=s.word("pc").evaluate()
        if pc in (ADMITTED,BLOCKED,0x4f7e94) and case in ("no uname","already ready","marker attached","marker attachment refused"):
            break
        if pc in (ADMITTED,BLOCKED) or (calls and calls[-1]=="errno" and pc in (0x4f7f20,0x4f7ef0)):break
        if pc==0x560574:
            registers(s,x0=114,x1=1)
            if s.word("x30").evaluate()==0x4f7e04:
                registers(s,x2=0);calls.append("lookup IPC readiness")
                x.returned(0x4f7e04,42 if existing else 0xffffffffffffffff)
            else:
                registers(s,x2=0x324);calls.append("record readiness")
                x.returned(0x4f7f7c,0xffffffffffffffff)
        elif pc==0x560544:
            registers(s,x0=42,x1=0,x2=0x1000);calls.append("attach marker")
            x.returned(0x4f7e1c,0xffffffffffffffff if case=="marker attachment refused" else 0x48000000)
        elif pc==0x4244f8:
            registers(s,x0=0x4f8250);calls.append("register IPC cleanup");x.returned(0x4f7e38,1)
        elif pc==0x563308:
            registers(s,x0=sp+8);calls.append("uname");x.returned(0x4f7e48,0xffffffffffffffff)
        elif pc==0x56046c:
            registers(s,x0=path_table(s)[1],x1=0)
            calls.append("open readiness path")
            x.returned(0x4f7ea4,0xffffffffffffffff if case=="open refused" else s.a.zx(32,fd))
        elif pc==0x57044c:
            registers(s,x0=s.a.zx(32,fd),x1=sp+544-145,x2=1)
            calls.append("read readiness byte")
            if case=="read interrupt":x.returned(0x4f7f30,0xffffffffffffffff)
            else:x.returned(0x4f7f30,int(case=="read one"))
        elif pc==0x560038:calls.append("errno");x.returned(s.word("x30").evaluate(),err)
        elif pc==0x5702b0:
            registers(s,x0=s.a.zx(32,fd));calls.append("close readiness fd");x.returned(s.word("x30").evaluate(),0)
        else:x.step(pc)
    stop=ADMITTED if existing or case in ("already ready","read one") else 0x4f7e94 if case=="no uname" else 0x4f7f20 if case=="read interrupt" else BLOCKED
    registers(s,pc=stop)
    if stop==ADMITTED:s.add("ready flag installed",cell(s,s.bv(FLAG),1),1)
    s.discharged()
    return dict(instructions=len(s.steps),claims=len(s.claims),calls=calls,stop=hex(stop))

def small_fd(raw,word_index,retry):
    """All 1024 low file descriptors: one arbitrary bit in its sixteen-word fd_set."""
    x,sp=interior(raw,0x4f7eb8)
    s=x.s
    low=s.symbol("bit in fd_set word",5)
    s.domain.append(s.a.bvult(low,s.bv(64)))
    fd=low+64*word_index
    put(s,"x20",fd)
    err=x.object("thread errno",0x51004000,4);x.init(err,s.bv(4,32))
    base=sp+544-144
    calls=0
    for _ in range(55):
        pc=s.word("pc").evaluate()
        if calls and pc in (0x4f7ef0,0x4f7f50):break
        if pc==0x567010:
            registers(s,x0=fd+1,x1=base,x2=0,x3=0,x4=0)
            for k in range(16):
                s.add("unique readiness bit",cell(s,base+8*k,8),(s.bv(1)<<low) if k==word_index else 0)
            x.returned(0x4f7f08,0xffffffffffffffff if retry else 1);calls+=1
        elif pc==0x560038:x.returned(s.word("x30").evaluate(),err)
        else:x.step(pc)
    registers(s,pc=0x4f7ef0 if retry else 0x4f7f50)
    require(calls==1,"missing readiness select")
    s.discharged()
    return dict(instructions=len(s.steps),claims=len(s.claims))

def initial_cache(raw):
    x=Run(raw,0x4f7a94,16)
    s=x.s
    [segment]=[v for v in s.segments if v[0]<=FLAG<v[0]+v[1]]
    require(segment[4]==6 and segment[0]+segment[3]<=FDS and SHM+8<=segment[0]+segment[1],
            "readiness globals no longer lie in initial zero fill")
    for i in range(4):x.global_at(FDS+40*i,4,s.symbol("prior cached fd "+str(i),2,32),True)
    for pc in range(0x4f7a94,0x4f7ab8,4):x.step(pc)
    registers(s,pc=x.lr,sp=x.sp,x0=1,**x.saved)
    for i in range(4):s.add("initial descriptor invalid",cell(s,s.bv(FDS+40*i),4),0xffffffff)
    s.discharged()
    return dict(readiness_flag_in_ELF_zero_fill=True,initial_descriptors=[-1]*4,
                default_keep_open=int.from_bytes(s.static(0x608684,4,6),"little"),paths=list(PATHS))

def qualify(raw,one):
    """A returning select/read readiness probe only qualifies with a result of exactly one."""
    x,sp=interior(raw,0x4f7f50);s=x.s
    status=s.symbol("nonnegative readiness result",1 if one else 0,32)
    s.domain.extend([s.a.bvsge(status,s.bv(0,32)),status==1 if one else status!=1])
    put(s,"x0",s.a.zx(32,status));put(s,"x20",11);put(s,"x21",0x60b000)
    x.global_at(FLAG,1,s.bv(0,8),True)
    counts=[]
    for _ in range(30):
        pc=s.word("pc").evaluate()
        if pc in (ADMITTED,BLOCKED):break
        if pc==0x5702b0:registers(s,x0=11);counts.append("close");x.returned(0x4f7f5c,0)
        elif pc==0x560574:
            registers(s,x0=114,x1=1,x2=0x324);counts.append("record readiness");x.returned(0x4f7f7c,2**64-1)
        else:x.step(pc)
    registers(s,pc=ADMITTED if one else BLOCKED)
    s.add("only an exact one qualifies readiness",cell(s,s.bv(FLAG),1),int(one))
    require(counts==(["close","record readiness"] if one else ["close"]),"readiness close/mark order")
    s.discharged()
    return dict(claims=len(s.claims),instructions=len(s.steps))
