"""Native dataflow at the group getter and the signature digest handling cut."""
from triton import Instruction, EXCEPTION, MemoryAccess
from width import Machine, BN, D, RET

GROUP, STACK, DIGEST, SCRATCH = 0x4000000, 0x5000000, 0x6000000, 0x8000000


class Calls(Machine):
    def __init__(self, code):
        super().__init__(code)
        self.domain=[self.a.bvtrue()==1]
        self.writes=[]
        self.visited=[]

    def step(self,pc):
        ins=Instruction(pc,self.code[pc])
        if self.t.processing(ins)!=EXCEPTION.NO_FAULT:
            raise ValueError(f'unsupported native instruction at {pc:#x}')
        self.steps+=1
        self.visited.append(pc)
        self.reads.extend((m.getLeaAst(),m.getSize()) for m,_ in ins.getLoadAccess())
        self.writes.extend((m.getLeaAst(),m.getSize()) for m,_ in ins.getStoreAccess())

    def skip(self,next_pc,result):
        # ABI calls may overwrite every volatile GPR, flags and LR. The
        # particular cut determines their result and relevant memory effect.
        for name in [*(f'x{i}' for i in range(19)), 'x30','n','z','c','v']:
            r=getattr(self.t.registers,name)
            self.t.symbolizeRegister(r,f'after_{next_pc:x}_{name}')
        self.put('x0',result)
        self.start(next_pc)

    def put(self,reg,value):
        if isinstance(value,int):
            self.t.concretizeRegister(getattr(self.t.registers,reg))
            self.reg(reg,value)
        else:
            self.t.assignSymbolicExpressionToRegister(self.t.newSymbolicExpression(value),getattr(self.t.registers,reg))


def callback(code, symbols):
    m=Calls(code)
    group=m.reg('x21',GROUP,True)
    order=m.mem(GROUP+16,8,BN,'group_order')
    m.domain=[order!=0]
    m.start(0x3cb9e0)
    m.until(0x3cb9f0)
    m.check(m.reg('x25')==order)
    [(addr,size)]=m.reads
    m.check(addr==group+16)
    if size!=8:raise ValueError('wrong getter width')
    # The authenticated scalar callback predecessor checks the inverse call
    # and preservation of X25 between this cut and 0x3cbbbc.
    digest=m.reg('x28',DIGEST,True)
    output=m.reg('x24',SCRATCH,True)
    stack=m.reg('sp',STACK,True)
    m.reg('x27',48)
    m.start(0x3cbbbc)
    m.until(symbols['BN_num_bits'][0])
    m.check(m.reg('x0')==order)
    m.skip(0x3cbbc4,384)
    m.until(symbols['BN_bin2bn'][0])
    m.check(m.reg('x0')==digest,m.reg('x1')==48,m.reg('x2')==output)
    m.domain.append(output!=0)
    m.skip(0x3cbbf4,output)
    m.until(0x3cbc24)
    write,=m.writes
    read=m.reads[-1]
    m.check(write[0]==stack+4,read[0]==stack+4,m.reg('x27')==48)
    if (write[1],read[1])!=(4,4) or any(pc in m.visited for pc in (0x3cbbd0,0x3cbc04,0x3cbc1c)):
        raise ValueError('digest was truncated or shifted')
    return dict(get_order_pc=hex(symbols['EC_GROUP_get0_order'][0]), width_call='0x3cbbc0',import_call='0x3cbbf0',
                input_bytes=48,first_shift_instruction_bypassed='0x3cbc04',
                next_modular_product_setup='0x3cbc24',decoded_instructions=m.steps)


def import_order(code, symbols, source, record):
    # Follow the actual concrete curve-record import with symbolic addresses
    # for the stack and allocated BIGNUM/limbs. No cryptographic input varies.
    m=Calls(code);a=m.a
    sp=m.reg('sp',STACK,True)
    old={i:m.reg(f'x{i}',0x900000+i*32,True) for i in range(19,30)}
    lr=m.reg('x30',RET,True)
    m.t.setConcreteMemoryAreaValue(source,record)
    m.reg('x0',source);m.reg('x1',48);m.reg('x2',0)
    m.start(symbols['BN_bin2bn'][0])
    while (pc:=m.t.getConcreteRegisterValue(m.t.registers.pc))!=RET:
        if pc==symbols['CRYPTO_zalloc'][0]:
            m.check(m.reg('x0')==24)
            m.skip(0x3a69a0,BN)
            bn=m.reg('x0',BN,True)
            m.domain.append(bn!=0)
            m.t.setConcreteMemoryAreaValue(BN,bytes(24))
        elif pc==symbols['bn_expand2'][0]:
            m.check(m.reg('x0')==bn,m.reg('x1')==6)
            limbs=m.mem(BN,8,D,'allocated_digits')
            m.mem(BN+12,4,6)
            m.skip(0x3a6a5c,bn)
        else:
            m.step(pc)
            dest=m.t.getConcreteRegisterValue(m.t.registers.pc)
            if m.reg('pc').isSymbolized():
                # The final RET uses the entry LR; all data-dependent branches
                # on this public record and successful allocations are fixed.
                if dest==RET:m.check(m.reg('pc')==lr)
                else:m.check(m.reg('pc')==dest)
        if m.steps>900: raise ValueError('unexpected native import path')
    # Every modeled memory access must translate to the explicitly supplied
    # stack, record, allocated header or six limbs under address separation.
    facts=[]
    def address(addr,n,write):
        pos=addr.evaluate()
        for base,limit,term in [(STACK-96,96,sp-96),(BN,24,bn),(D,48,limbs),
                                 (source,0 if write else 48,a.bv(source,64))]:
            if base<=pos and pos+n<=base+limit:
                facts.append(addr==term+(pos-base));return
        raise ValueError('import touched unspecified storage')
    for addr,n in m.reads:address(addr,n,False)
    for addr,n in m.writes:address(addr,n,True)
    for index in range(6):
        digits=m.t.getMemoryAst(MemoryAccess(D+8*index,8))
        facts.append(digits==int.from_bytes(record[::-1][8*index:8*index+8],'little'))
    facts.extend([m.reg('sp')==sp,m.reg('x0')==bn,m.reg('pc')==lr,
                  m.t.getMemoryAst(MemoryAccess(BN+8,4))==6,m.t.getMemoryAst(MemoryAccess(BN+16,4))==0,
                  *(m.reg(f'x{i}')==v for i,v in old.items())])
    m.check(*facts)
    return dict(instructions=m.steps,reads=len(m.reads),writes=len(m.writes),source=hex(source),
                top=6,sign=0,bytes=48,helpers=['CRYPTO_zalloc(24)','bn_expand2(fresh,6)'])


def copy_order(code, symbols, flagged, expand):
    src, target, source_digits, target_digits = BN,BN+256,D,D+1024
    m=Calls(code);a=m.a
    out=m.reg('x0',target,True); source=m.reg('x1',src,True)
    sp=m.reg('sp',STACK,True);lr=m.reg('x30',RET,True)
    old={i:m.reg(f'x{i}',0x900000+i*32,True) for i in range(19,30)}
    cap=m.mem(src+12,4,7,'source_capacity')
    capacity=m.mem(target+12,4,0 if expand else 12,'destination_capacity')
    flag=m.mem(src+20,1,4 if flagged else 0,'source_flags')
    m.mem(src+8,4,6);m.mem(src+16,4,0)
    sd=m.mem(src,8,source_digits,'source_digits')
    dd=m.mem(target,8,target_digits,'target_digits')
    need=cap if flagged else a.bv(6,32)
    m.domain=[source!=out,out!=0,(flag&4)==(4 if flagged else 0),a.bvuge(cap,a.bv(6,32)),
              a.bvule(cap,a.bv(0x7fffffff,32)),a.bvule(capacity,a.bv(0x7fffffff,32)),
              a.bvult(capacity,need) if expand else a.bvuge(capacity,need)]
    m.start(symbols['BN_copy'][0]);copied,expanded=False,False
    while (pc:=m.t.getConcreteRegisterValue(m.t.registers.pc))!=RET:
        if pc==symbols['bn_expand2'][0]:
            m.check(m.reg('x0')==out,m.reg('w1')==need)
            dd=m.mem(target,8,target_digits+256,'grown_target_digits')
            grown=m.mem(target+12,4,12,'grown_target_capacity')
            m.domain.extend([a.bvuge(grown,need),a.bvule(grown,a.bv(0x7fffffff,32))])
            m.skip(0x3a67ec,out)
            expanded=True
        elif pc==symbols['memcpy'][0]:
            m.check(m.reg('x0')==dd,m.reg('x1')==sd,m.reg('x2')==a.zx(32,need)*8)
            m.skip(0x3a680c,dd)
            copied=True
        else:
            m.step(pc)
            dest=m.t.getConcreteRegisterValue(m.t.registers.pc)
            if m.reg('pc').isSymbolized():
                m.check(m.reg('pc')==(lr if dest==RET else dest))
        if m.steps>70:raise ValueError('unexpected BN_copy path')
    if not copied or expanded!=expand:raise ValueError('missing BN_copy transfer')
    facts=[m.reg('x0')==out,m.reg('sp')==sp,m.reg('pc')==lr,
           m.t.getMemoryAst(MemoryAccess(target+8,4))==6,m.t.getMemoryAst(MemoryAccess(target+16,4))==0,
           *(m.reg(f'x{i}')==v for i,v in old.items())]
    facts.append(a.bvuge(m.t.getMemoryAst(MemoryAccess(target+12,4)),need))
    for accesses, source_len in [(m.reads,24),(m.writes,0)]:
        for addr,n in accesses:
            pos=addr.evaluate()
            for base,limit,term in [(STACK-48,48,sp-48),(src,source_len,source),(target,24,out)]:
                if base<=pos and pos+n<=base+limit:
                    facts.append(addr==term+(pos-base));break
            else:raise ValueError('BN_copy touched unspecified storage')
    m.check(*facts)
    return dict(instructions=m.steps,limbs_copied='source capacity' if flagged else 6,
                destination_expanded=expand,top=6,sign=0)


def constructor(code,symbols,table_addr,table,params,record):
    """Execute the named-curve lookup, generator order copy and ordinary return."""
    m=Calls(code); a=m.a
    m.t.setConcreteMemoryAreaValue(table_addr,table)
    m.t.setConcreteMemoryAreaValue(params,record)
    m.reg('x0',0);m.reg('x1',0);m.reg('x2',715);m.reg('sp',STACK);m.reg('x30',RET)
    m.start(symbols['EC_GROUP_new_by_curve_name_ex'][0])
    tags={}
    import_sites=(0x3c0690,0x3c06a8,0x3c06c0,0x3c07fc,0x3c0814,0x3c0850)
    point=0xa100000
    def take(site,name,args,result,tag=None):
        if m.t.getConcreteRegisterValue(m.t.registers.pc)!=symbols[name][0]:
            raise ValueError('unexpected callee at '+hex(site))
        if args:
            m.check(*(m.reg(f'x{i}')==v for i,v in enumerate(args)))
        m.skip(site+4,result)
        if tag:
            tags[tag]=m.reg('x0',result,True)
            m.domain.append(tags[tag]!=0)
    while True:
        pc=m.t.getConcreteRegisterValue(m.t.registers.pc)
        if pc==RET:
            m.check(m.reg('x0')==tags['group'],m.reg('sp')==STACK,
                    m.t.getMemoryAst(MemoryAccess(GROUP+16,8))==tags['destination'])
            break
        if m.steps>420:
            raise ValueError('unexpected constructor loop')
        m.step(pc)
        dst=m.t.getConcreteRegisterValue(m.t.registers.pc)
        if m.reg('pc').isSymbolized():m.check(m.reg('pc')==dst)
        if pc in import_sites:
            i=import_sites.index(pc)
            take(pc,'BN_bin2bn',[params+36+48*i,48,0],BN+256*i,i if i else 'field')
        elif pc==0x3c057c:take(pc,'BN_CTX_new_ex',[0],SCRATCH,'ctx')
        elif pc==0x3c0794:
            take(pc,'EC_GROUP_new_curve_GFp',[tags['field'],tags[1],tags[2],tags['ctx']],GROUP,'group')
            m.mem(GROUP+64,8,BN+4096,'field_in_group')
            tags['destination']=m.mem(GROUP+16,8,BN+8192,'group_order_destination')
            m.mem(GROUP+8,8,0);m.mem(GROUP+24,8,BN+12288)
            m.domain.append(tags['destination']!=0)
            m.domain.append(m.t.getMemoryAst(MemoryAccess(GROUP+64,8))!=0)
        elif pc==0x3c07d8:take(pc,'EC_GROUP_set_curve_name',[tags['group'],715],0)
        elif pc==0x3c07e0:take(pc,'EC_POINT_new',[tags['group']],point,'point')
        elif pc==0x3c0838:take(pc,'EC_POINT_set_affine_coordinates',[tags['group'],tags['point'],tags[3],tags[4],tags['ctx']],1)
        elif pc==0x3c0868:take(pc,'BN_set_word',[tags[3],1],1)
        elif pc==0x3c0884:
            m.check(m.reg('x0')==tags['group'],m.reg('x1')==tags['point'],m.reg('x2')==tags[5],m.reg('x3')==tags[3])
        elif pc in (0x3c68e8,0x3c68f4,0x3c6974,0x3c6980,0x3c69dc):
            name='BN_is_zero' if pc in (0x3c68e8,0x3c6974) else 'BN_is_negative'
            arg=tags[5] if pc in (0x3c6974,0x3c6980) else tags[3] if pc==0x3c69dc else m.t.getMemoryAst(MemoryAccess(GROUP+64,8))
            take(pc,name,[arg],0)
        elif pc in (0x3c698c,0x3c699c):
            take(pc,'BN_num_bits',[tags[5] if pc==0x3c698c else m.t.getMemoryAst(MemoryAccess(GROUP+64,8))],384)
        elif pc==0x3c6a18:take(pc,'EC_POINT_new',[tags['group']],point+256,'generator')
        elif pc==0x3c6a28:take(pc,'EC_POINT_copy',[tags['generator'],tags['point']],1)
        elif pc==0x3c6a38:
            m.domain.append(tags['destination']!=tags[5])
            take(pc,'BN_copy',[tags['destination'],tags[5]],tags['destination'])
        elif pc==0x3c6a48:take(pc,'BN_is_zero',[tags[3]],0)
        elif pc==0x3c6a70:take(pc,'BN_copy',[BN+12288,tags[3]],BN+12288)
        elif pc==0x3c6a7c:take(pc,'BN_is_odd',[tags['destination']],1)
        elif pc==0x3c6a98:
            m.check(m.reg('x0')==tags['group'],m.reg('x30')==0x3c0888,
                    m.reg('pc')==symbols['ec_precompute_mont_data'][0])
            m.skip(0x3c0888,1)
        elif pc==0x3c08a0:take(pc,'EC_GROUP_set_seed',[tags['group'],params+16,20],20)
        elif pc==0x3c08ac:take(pc,'EC_GROUP_get_asn1_flag',[tags['group']],1)
        elif pc==0x3c08bc:take(pc,'OBJ_nid2obj',[715],BN+16384)
        elif pc==0x3c08c8:take(pc,'OBJ_length',[BN+16384],5)
        elif pc==0x3c08e0:take(pc,'ASN1_OBJECT_free',[BN+16384],0)
        elif pc==0x3c0980:take(pc,'EC_POINT_free',[tags['point']],0)
        elif pc==0x3c0988:take(pc,'BN_CTX_free',[tags['ctx']],0)
        elif pc in (0x3c0990,0x3c0998,0x3c09a0,0x3c09a8,0x3c09b0,0x3c09b8):
            idx={0x3c0990:'field',0x3c0998:1,0x3c09a0:2,0x3c09a8:5,0x3c09b0:3,0x3c09b8:4}[pc]
            take(pc,'BN_free',[tags[idx]],0)
    return dict(instructions=m.steps,curve_nid=715,imports=[hex(params+36+48*i) for i in range(6)],
                install_copy='0x3c6a38',order_slot=16)


def duplicate(code,symbols,km,km_bytes,gm,gm_bytes,seed):
    """Fresh key, regular named Montgomery group; ABI-framed ancillary operations."""
    m=Calls(code)
    src=GROUP; dst=GROUP+1024; key=GROUP+2048
    m.t.setConcreteMemoryAreaValue(key,bytes(128))
    for group in (src,dst):
        m.t.setConcreteMemoryAreaValue(group,bytes(184));m.mem(group,8,gm)
    m.t.setConcreteMemoryAreaValue(km,km_bytes);m.t.setConcreteMemoryAreaValue(gm,gm_bytes)
    m.mem(key,8,km);m.mem(src+8,8,BN+0x200);m.mem(src+24,8,BN+0x300)
    m.mem(dst+24,8,BN+0x400);m.mem(src+32,4,715);m.mem(src+48,8,seed)
    m.mem(src+56,8,20);m.mem(src+144,8,BN+0x500)
    origin=m.mem(src+16,8,BN,'old_order')
    clone=m.mem(dst+16,8,BN+256,'new_order')
    m.domain=[origin!=0,clone!=0,origin!=clone]
    m.reg('x0',key);m.reg('x1',src);m.reg('sp',STACK);m.reg('x30',RET)
    m.start(symbols['EC_KEY_set_group'][0])
    copied=False
    calls={
        0x3c587c:('EC_GROUP_free',[0],0),
        0x3c6880:('ossl_ec_group_new_ex',[0,0,gm],dst),
        0x3c6570:('BN_MONT_CTX_new',[],BN+0x600),
        0x3c6580:('BN_MONT_CTX_copy',[BN+0x600,BN+0x500],BN+0x600),
        0x3c65a8:('EC_POINT_new',[dst],BN+0x700),
        0x3c65b8:('EC_POINT_copy',[BN+0x700,BN+0x200],1),
        0x3c6614:('BN_copy',[clone,origin],clone),
        0x3c6624:('BN_copy',[BN+0x400,BN+0x300],BN+0x400),
        0x3c665c:('CRYPTO_free',[0],0),
        0x3c666c:('CRYPTO_malloc',[20],BN+0x800),
        0x3c6680:('memcpy',[BN+0x800,seed,20],BN+0x800),
    }
    while (pc:=m.t.getConcreteRegisterValue(m.t.registers.pc))!=RET:
        if m.steps>280:raise ValueError('unexpected duplicate path')
        m.step(pc)
        nxt=m.t.getConcreteRegisterValue(m.t.registers.pc)
        if m.reg('pc').isSymbolized():m.check(m.reg('pc')==nxt)
        if pc in calls:
            n,args,res=calls[pc]
            if nxt!=symbols[n][0]:raise ValueError('duplicate callee differs')
            if args:m.check(*(m.reg(f'x{i}')==v for i,v in enumerate(args)))
            m.skip(pc+4,res)
            if pc==0x3c6614:copied=True
        elif pc==0x3c66bc:
            m.check(m.reg('x0')==dst,m.reg('x1')==src,m.reg('x30')==0x3c6894,
                    m.reg('pc')==symbols['ossl_ec_GFp_mont_group_copy'][0])
            m.skip(0x3c6894,1)
    m.check(m.reg('x0')==1,m.t.getMemoryAst(MemoryAccess(key+24,8))==dst)
    if not copied:raise ValueError('no order was copied')
    m.reg('x0',key);m.reg('x30',RET);m.start(symbols['EC_KEY_get0_group'][0]);m.until(RET)
    m.check(m.reg('x0')==dst)
    m.start(symbols['EC_GROUP_get0_order'][0]);m.until(RET);m.check(m.reg('x0')==clone)
    return dict(instructions=m.steps,group_copy_site='0x3c6614',method_tail='ossl_ec_GFp_mont_group_copy',
                key_group_slot=24,group_order_slot=16)
