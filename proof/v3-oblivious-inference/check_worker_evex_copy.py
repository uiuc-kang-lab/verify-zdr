"""Exact EVEX moves used to copy the enrolled 120-byte static TLS initializer."""

# Encoding, YMM number, byte displacement, relative to end, store.
MOVES={
    0xdc5a49:("62e1fe286f06",16,0,False,False),
    0xdc5b16:("62e1fe286f4e01",17,32,False,False),
    0xdc5ad1:("62e1fe286f5416ff",18,-32,True,False),
    0xdc5ad9:("62e1fe286f5c16fe",19,-64,True,False),
    0xdc5ae1:("62e1fe287f07",16,0,False,True),
    0xdc5ae7:("62e1fe287f4f01",17,32,False,True),
    0xdc5aee:("62e1fe287f5417ff",18,-32,True,True),
    0xdc5af6:("62e1fe287f5c17fe",19,-64,True,True),
}


def move(m,code,pc,readable,writable):
    encoding,number,disp,end,store=MOVES[pc]
    size=len(encoding)//2
    if code[:size]!=bytes.fromhex(encoding) or m.get("rdx")!=120:
        raise ValueError("different TLS vector copy")
    addr=m.get("rdi" if store else "rsi")+disp+(120 if end else 0)
    if not any(lo<=addr and addr+32<=hi for lo,hi in (writable if store else readable)):
        raise ValueError("TLS vector copy outside qualified memory")
    zmm=getattr(m.r,f"zmm{number}")
    if store:
        value=m.cpu.getRegisterAst(zmm)
        for i in range(32):
            m.assign(addr+i,m.a.extract(8*i+7,8*i,value))
    else:
        value=m.a.zx(256,m.mem(addr,32))
        m.cpu.assignSymbolicExpressionToRegister(m.cpu.newSymbolicExpression(value),zmm)
    m.setreg("rip",pc+size)
    cells=((addr,32),)
    return (pc,(),cells) if store else (pc,cells,())


def short_strchrnul(m,image,readable):
    """The short, page-contained EVEX route through the first KMOVD.

    Only fully public operands enter this concrete vector model. The mask
    lives from VPTESTNMB to KMOVD and is overwritten at each such invocation.
    """
    pc=0xdcf880
    expected=bytes.fromhex("62e27d287ac689f825ff0f00003de00f0000774a"
                           "62e1fe286f0f62a1fd20efd162a17520dad262b26e2026c2c5fb93c0")
    if image.load(pc,len(expected),5)!=expected:
        raise ValueError("different EVEX strchrnul prefix")
    from triton import Instruction
    from check_complete_auth_entry import process_instruction
    addr=m.get("rdi")
    if addr%4096>4096-32 or not any(lo<=addr and addr+32<=hi for lo,hi in readable):
        raise ValueError("unqualified public strchrnul window")
    needle=m.get("rsi") & 255
    data=[m.fixed(m.mem(addr+i)) for i in range(32)]
    repeated=bytes([needle])*32
    result=bytes(min(x^needle,x) for x in data)
    mask=sum((x==0)<<i for i,x in enumerate(result))
    if mask==0:
        raise ValueError("different public format-string extent")
    rows=[(pc,[],[])]
    m.setreg("zmm16",int.from_bytes(repeated,"little"))
    pc+=6
    while pc<0xdcf894:
        code=image.load(pc,15,5)
        m.setreg("rip",pc)
        ins=Instruction(pc,code)
        process_instruction(m,ins,code,pc)
        rows.append((pc,[],[]))
        pc=m.get("rip")
    if pc!=0xdcf894:
        raise ValueError("escaped page-contained strchrnul")
    m.setreg("zmm17",int.from_bytes(bytes(data),"little"))
    m.setreg("zmm18",int.from_bytes(result,"little"))
    m.setreg("rax",mask)
    rows.extend([(pc,[(addr,32)],[]),(pc+6,[],[]),(pc+12,[],[]),(pc+18,[],[]),(pc+24,[],[])])
    m.setreg("rip",0xdcf8b0)
    return rows
