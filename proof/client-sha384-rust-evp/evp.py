"""Follow the selected positive Rust and EVP SHA-384 call chain down to the numerical routines."""
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
sys.path.insert(0,str(ROOT/'proof/client-cose-signature'))
from machine import Slice,cell,slot,setmem,region,Counterexample
import struct

HASH=0x38fe28
INIT,UPDATE,FINAL=0x45cf3c,0x45d360,0x45d274
LEGACY=0x598570
LIMIT=16405  # largest source Sig_structure, including header
CALLBACKS={128:0x4a2628,136:0x4a27ac,144:UPDATE,152:0x4a265c,240:0}
# Self-register, stack and SIMD scratch operations made by this ordinary path.
CPU_REGS={'sp','n','z','c','v',*(f'x{i}' for i in range(31)),*(f'q{i}' for i in range(32)),*(f'v{i}' for i in range(32))}

def run_path(image,empty):
    s=Slice(image,0x38f7fc)
    for i in range(32):s.t.symbolizeRegister(getattr(s.r,f"q{i}"),f"entry_q{i}")
    stackmem=region(s,'stack_and_owned_frames',0x55000000,0x400)
    top=slot(s,stackmem,0x400);s.domain.append(s.a.equal(top&s.bv(15),s.bv(0)))
    hash_sp=top-s.bv(192)
    rust_out=hash_sp
    evp=region(s,'new_evp_context',0x58000000,72)
    alg=region(s,'new_sha_state',0x59000000,216)
    fetched=region(s,'fetched_method',0x5a000000,248,False)
    provider=region(s,'selected_provider',0x5b000000,232,False)
    pctx=region(s,'selected_provider_context',0x5c000000,8,False)
    dest=region(s,'adapter_option',0x5e000000,49)
    length=s.symbol('public_message_length',0 if empty else 4309)
    s.domain.extend([s.a.bvule(length,s.bv(LIMIT)),s.a.equal(length,s.bv(0)) if empty else s.a.bvugt(length,s.bv(0))])
    # Empty Rust slices may use a nonnull dangling pointer. For nonempty slices
    # separate only their live bytes, with no reservation beyond the real message.
    message=s.symbol('public_message',0x56000000)
    end=message+length
    s.domain.extend([s.a.distinct(message,s.bv(0)),s.a.bvuge(end,message)])
    for p,n in [(r.pointer,r.size) for r in s.regions]:
        s.domain.append(s.a.lor([s.a.equal(length,s.bv(0)),s.a.bvule(end,p),s.a.bvule(p+s.bv(n),message)]))
    s.reg(s.r.sp,top);s.reg(s.r.x1,message);s.reg(s.r.x2,length);s.reg(s.r.x8,dest)
    lr=s.symbol('return_pc',0x380008);s.reg(s.r.x30,lr)
    initial_callee={i:s.word('x'+str(i)) for i in range(19,30)}
    digits=[s.symbol('final_digest_'+str(i),i+1,8) for i in range(48)]
    initialized=set()
    def put(ptr,value):
        setmem(s,ptr,value)
        start=ptr.evaluate()
        initialized.update(range(start,start+value.getBitvectorSize()//8))
    # Preexisting initialized provider lookup result; do not model the fetch algorithm by storing an arbitrary digest.
    put(slot(s,fetched,112),provider)
    for off,cb in CALLBACKS.items():put(slot(s,fetched,off),s.bv(cb))
    put(slot(s,provider,216),pctx)
    # The binary's legacy descriptor has a RELRO mapping. Bind actual ELF bytes to each loaded field.
    def linked(addr,size):
        for base,_,off,filesz,flags in s.segments:
            if base<=addr and addr+size<=base+filesz:return image[off+addr-base:off+addr-base+size]
        raise ValueError('unmapped literal')
    descriptor=linked(LEGACY,248)
    if int.from_bytes(descriptor[:4],'little')!=673 or int.from_bytes(descriptor[8:12],'little')!=48:
        raise ValueError('different original SHA384 descriptor')
    oid=0x5a2c48+673*40
    name=struct.unpack_from('<Q',linked(oid,40))[0]
    lookup_name=s.bv(name)
    if linked(name,7)!=b'SHA384\0':raise ValueError('wrong SHA384 OID short name')
    phoff=struct.unpack_from('<Q',image,32)[0]
    stride,count=struct.unpack_from('<HH',image,54)
    relro=[]
    for i in range(count):
        kind,flags,_,addr,_,_,n,_=struct.unpack_from('<IIQQQQQQ',image,phoff+stride*i)
        if kind==0x6474e552 or (kind==1 and not flags&2):relro.append((addr,n))
    rom=[(LEGACY,248),(oid,40),(name,7)]
    for ptr,n in rom+[(0x5cc260,160),(0x20b6de,1)]:
        if not any(a<=ptr and ptr+n<=a+size for a,size in relro):raise ValueError('expected read-only or RELRO literal')
    if linked(0x20b6de,1)!=b'\0':raise ValueError('default properties must be empty')
    for base,n in rom:
        s.t.setConcreteMemoryAreaValue(base,linked(base,n))
    table=dict(struct.iter_unpack('<QQ',linked(0x5cc260,160)))
    if any(table[i]!=CALLBACKS[120+8*i] for i in range(1,5)):raise ValueError('wrong linked dispatch')
    scratch={}
    def workspace(label,n):
        sp=s.word('sp');depth=top.evaluate()-sp.evaluate()
        if depth+n>0x400 or depth<0:raise ValueError('numerical workspace outside owned stack')
        s.add(label+' stack',sp,top-s.bv(depth))
        s.add(label+' scratch alignment',(sp-s.bv(n))&s.bv(15),0)
        scratch[label]={'entry_sp_below_adapter':depth,'scratch_below_entry_sp':n}
    def check_result():
        s.add('Rust Result success tag',cell(s,rust_out,4),0)
        s.add('actual length of DigestBytes',cell(s,slot(s,rust_out,72),8),48)
        for j,d in enumerate(digits):s.add('original numerical digest byte in Rust Result',cell(s,slot(s,rust_out,8+j)),d)
        for i in range(48,64):s.add('zero tail of DigestBytes',cell(s,slot(s,rust_out,8+i)),0)

    captured=[];external=[];steps=[];semantics=[];output=None
    state='unallocated'
    def regs(rows):
        for reg,val in rows:s.add('ABI '+reg,s.word(reg),val)
    def call(tag,addr,result=None):
        s.add(tag+' return address',s.word('x30'),addr)
        low=stackmem.evaluate(); high=s.word('sp').evaluate()
        initialized.difference_update(range(low,high))
        s.havoc(tag)
        s.reg(s.r.pc,s.bv(addr))
        if result is not None:s.reg(s.r.x0,result if not isinstance(result,int) else s.bv(result))
        external.append(tag)
    def original(pc):
        ins=s.step(pc,CPU_REGS)
        for write,items in ((False,ins.getLoadAccess()),(True,ins.getStoreAccess())):
            for m,_ in items:
                addr,n=m.getAddress(),m.getSize()
                if not write and any(base<=addr and addr+n<=base+size for base,size in rom):
                    s.add('fixed linked literal or descriptor field',m.getLeaAst(),addr);continue
                regs_here=[r for r in s.regions if r.witness<=addr and addr+n<=r.witness+r.size]
                if len(regs_here)!=1 or (write and not regs_here[0].writable):
                    raise ValueError(f'unexpected native footprint at {pc:#x}, {addr:#x} + {n}')
                obj=regs_here[0];s.add('owned object effective address',m.getLeaAst(),slot(s,obj.pointer,addr-obj.witness))
                if write:
                    initialized.update(range(addr,addr+n))
                elif any(i not in initialized for i in range(addr,addr+n)):
                    raise ValueError(f'uninitialized native load {pc:#x} {obj.name}+{addr-obj.witness:#x}/{n}')
                if write and obj.name=='new_sha_state':raise ValueError('caller altered numerical state between low-level calls')
        steps.append(pc)
    digest_buffer=top-s.bv(0x1f0)
    evp_arguments={
        0x3eb03c:[('x0',evp),('x1',LEGACY),('x2',0)],                 # DigestInit_ex
        0x4a2628:[('x0',pctx)],                                       # provider newctx
        0x4a27ac:[('x0',alg),('x1',0)],                               # provider init
        0x3eb048:[('x0',evp),('x1',message),('x2',length)],           # DigestUpdate
        0x3eb184:[('x0',evp),('x1',digest_buffer),('x2',top-s.bv(0x148))],
        0x407ae0:[('x0',evp)],                                        # get_size_ex
        0x4a265c:[('x0',alg),('x1',digest_buffer),('x2',top-s.bv(0x258)),('x3',48)],
    }
    def zero(ptr,n):
        for j in range(0,n,8):put(slot(s,ptr,j),s.bv(0))
    for _ in range(650):
        pc=s.word('pc').evaluate()
        if pc==lr.evaluate():break
        if pc in (0x391ab4,0x429784,0x405898,INIT,UPDATE,FINAL,0x3eaa60):
            s.add("external or numerical call target",s.word("pc"),pc)
        if pc==HASH:
            regs([('x0',LEGACY),('x1',message),('x2',length),('x8',rust_out),('sp',hash_sp),('x30',0x38f834)])
        if pc==0x38f834:check_result()
        if pc==0x391ab4:
            call('global_openssl_init',0x38fe60)
        elif pc==0x429784:
            if state=='unallocated':
                regs([('x0',72)]);zero(evp,72);call('allocate_zeroed_evp',0x38fe64,evp);state='evp'
            else:
                if state!='fetched':raise ValueError('wrong algorithm allocation order')
                regs([('x0',216)]);zero(alg,216);call('allocate_zeroed_sha',0x3eae58,alg);state='context'
        elif pc==0x43bf18:
            regs([('x0',673)]);original(pc)
        elif pc==0x405898:
            if state!='evp':raise ValueError('unexpected provider lookup')
            regs([('x0',0),('x1',1),('x2',lookup_name),('x3',0x20b6de),('x4',0x3ebe00),('x5',0x3ec26c),('x6',0x3ec290)])
            for i,b in enumerate(b'SHA384\0'):s.add('registered digest lookup name',cell(s,slot(s,lookup_name,i)),b)
            call('fetch_registered_sha384_method',0x3eafc4,fetched);state='fetched'
        elif pc==INIT:
            if state!='context':raise ValueError('numerical initialization must follow allocation')
            workspace('init',0)
            regs([('x0',alg)])
            captured.append(('init',pc));call('numerical_sha384_init',0x4a27cc,1);state='initialized'
        elif pc==UPDATE:
            if empty or state!='initialized':raise ValueError('unexpected numerical update')
            workspace('update',224)
            regs([('x0',alg),('x1',message),('x2',length)])
            captured.append(('update',pc));call('numerical_sha384_update',0x38fbc8,1);state='updated'
        elif pc==FINAL:
            if state!=('initialized' if empty else 'updated'):raise ValueError('unmatched numerical SHA384 context')
            output=s.word('x0')
            workspace('final',208)
            regs([('x0',hash_sp-s.bv(0x160-0x30)),('x1',alg)])
            s.add('final output above scratch',s.a.ite(s.a.bvuge(output,s.word('sp')),s.bv(1),s.bv(0)),1)
            captured.append(('final',pc));call('numerical_sha384_final',0x4a26a0,1)
            for j,d in enumerate(digits):put(slot(s,output,j),d)
            state='final'
        elif pc==0x3eaa60:
            if state!='final':raise ValueError('premature deallocation')
            regs([('x0',evp)])
            call('release_evp_context',0x39049c);state='freed'
        else:
            if pc in evp_arguments:
                regs(evp_arguments[pc]);semantics.append(pc)
            original(pc)
    else:raise ValueError('unexpected long native path')
    if state!='freed' or captured!=([('init',INIT),('final',FINAL)] if empty else [('init',INIT),('update',UPDATE),('final',FINAL)]):
        raise ValueError('different numerical call order')
    if semantics!=[0x3eb03c,0x4a2628,0x4a27ac,0x3eb048,0x3eb184,0x407ae0,0x4a265c]:
        raise ValueError('missing or repeated public EVP operation')
    regs([('pc',lr),('sp',top),*((f'x{i}',v) for i,v in initial_callee.items())])
    if steps.count(HASH)!=1 or steps.count(0x38f834)!=1:raise ValueError('Rust result did not reach its adapter')
    s.add('Nitro Option tag',cell(s,dest),1)
    for j,d in enumerate(digits):s.add('Nitro digest payload',cell(s,slot(s,dest,1+j)),d)
    s.discharged()
    return {'original_instructions':len(steps),'dual_solver_conditions':len(s.claims),'numerical_calls':captured,
            'evp_and_provider_entries':semantics,'summaries':external,'digest_bytes_checked':48,'numerical_workspaces':scratch}
