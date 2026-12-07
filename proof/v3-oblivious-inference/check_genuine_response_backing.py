"""Connect the approved response width to the actual genuine checkpoint's returned Vec."""
from hashlib import sha256
from pathlib import Path
from triton import MemoryAccess
import argparse
import json

from check_genuine_frame import DIRECT_CLIENT
from check_genuine_request_cleanup import require
from check_uniform_decode import check_scope
from check_uniform_qualification import check_allocation, constructor, routine
from check_uniform_exchange_publication import saved_argument
from check_tokenizer_memory_calls import resolver_slots
from check_wipe import block
from compare_response_decoder import Image as Linked
from check_recipient_slot_count import END, Image, OUTPUT, STACK, STATE, machine, prove, step, substitute

WORKER, PUBLISH, TAKE = 0xa727f0,0xa71980,0xa7f3d0
READ, SEND, NEW, CONSTRUCT = 0xa80220,0xa80820,0xd11760,0xd11f10
COORD = STACK+0x10000
SCOPE_FRAME = COORD-0x220
REQUEST_FRAME = COORD+0x210
SLOT = COORD+0x18
FRAME = STACK - 6*8 - 0x5e8


def helpers(path):
    i=Linked(path,DIRECT_CLIENT)
    check_allocation(i)
    require(constructor(i)==CONSTRUCT,"response constructor")
    check_scope(i,False,WORKER,resolver_slots(i),direct=True)
    worker = routine(i,"28___rust_begin_short_backtrace","18genuine_checkpoint3run","15genuine_request")
    # r is a zero-extended u32. Both additions fit u64. Follow the original
    # capture register to wire and plaintext allocation calls on every path.
    saved_argument(worker,"rbx",0x5e,0x191)
    saved_argument(worker,"rbx",0x5e,0x1d2)
    block(worker,0xa72981,"lea 0x22(%rbx),%r13")
    block(worker,0xa729c2,"add $0xa,%rbx\nlea 0x60(%rsp),%rdi\nmov %rbx,%rsi\ncall *%r13")
    read = routine(i,"14PaddedAwaiting","16read_and_deliver","11ReceiptHash")
    block(read,0xa80234,"mov %r8,%rbp\nmov %rcx,%rbx\nmov %rdx,%r12\nmov %rsi,%r14\nmov %rdi,0x8(%rsp)")
    block(read,0xa80283,"mov 0x130(%r14),%eax\nadd $0x22,%rax\ncmp %rax,%rbp\njne a80531")
    block(worker,0xa72a61,"cmpb $0x3,0x78(%rsp)\njne a72b00")
    block(read,0xa80531,"xor %ecx,%ecx\nmov 0x8(%rsp),%rbx\nmov %cl,(%rbx)")
    # Both wrappers pass their caller's output object all the way to scope.
    req = routine(i,"18genuine_checkpoint7requestNtNt","NCNvB4_15genuine_request")
    run = routine(i,"18genuine_checkpoint3runNtNt","NCNvB4_15genuine_request")
    scope = routine(i,"6scoped5scopeNCINvNt","18genuine_checkpoint3run")
    saved_argument(scope,"rbx",0x17,0x45)
    block(scope,0xa788b5,"mov %rbx,0x78(%rsp)")
    require([pc for pc,(_,op) in scope.items() if "0x78(%rsp)" in op]==[0xa788b5,0xa78c09],
            "scope return destination changed")
    saved_argument(req,"rbx",0x19,0x2c7)
    saved_argument(run,"rbx",0x14,0x142)
    block(req,0xa7fc87,"mov %rbx,%rdi\nmov %r14,%rsi\nmov %r15,%rcx\nmov %r12,%r8\ncall a7f730")
    block(run,0xa7f872,"mov %rbx,%rdi\ncall a78870")


def limit_guard(image):
    # Connect a symbolic u32 from the captured session to both distinct
    # additions and the actual mismatch edge of read_and_deliver.
    m=machine(image,WORKER,READ+image.sizes[READ])
    m.setreg("rsp",FRAME)
    m.cpu.symbolizeMemory(MemoryAccess(FRAME+0x4bc,4))
    limit=m.a.zx(32,m.mem(FRAME+0x4bc,4))
    step(m,0xa7284e,())
    for slot,target in {**image.relative,**image.irelative}.items():
        m.put(slot,8,target)
    m.setreg("r15",STATE)
    pc=0xa72981
    while pc!=READ:
        require(0xa72981<=pc<0xa72a5d,"symbolic width prefix escaped")
        site=pc
        pc=step(m,pc,((FRAME-64,FRAME+0x600),))
        if pc==0xa846ad:
            pc=m.ret()
        elif pc==0xa846a8:
            prove(m,m.cpu.getRegisterAst(m.r.rdi),limit+34)
            pc=m.ret()
            m.setreg("rax",OUTPUT)
        elif pc==NEW:
            dest=m.get("rdi")
            length=m.cpu.getRegisterAst(m.r.rsi)
            require(site in (0xa729bf,0xa729ce),"unexpected buffer construction")
            prove(m,length,limit+(14 if site==0xa729bf else 10))
            for offset in (0,16):
                m.cpu.assignSymbolicExpressionToMemory(m.cpu.newSymbolicExpression(length),MemoryAccess(dest+offset,8))
            m.put(dest+8,8,STATE+site)
            pc=m.ret()
            m.setreg("rax",dest)
        elif pc==0xdc04c0:
            require((m.get("rsi"),m.get("rdi"),m.get("rdx"))==(FRAME+0x4c0,FRAME+0x110,0x123),
                    "pending state copy overlaps buffer headers")
            pc=m.ret()
            m.setreg("rax",FRAME+0x110)
    wire=m.cpu.getRegisterAst(m.r.r8)
    plain=m.mem(m.get("rsp")+24,8)
    prove(m,wire,limit+34)
    prove(m,plain,limit+10)
    require(m.get("rcx")==OUTPUT and m.fixed(m.mem(m.get("rsp")+16,8))==STATE+0xa729ce,
            "wrong slices at decryption entry")
    m.cpu.assignSymbolicExpressionToRegister(m.cpu.newSymbolicExpression(wire),m.r.rbp)
    m.setreg("r14",STATE)
    m.put(STATE+0x130,4,16) # authenticated approval limit
    for pc in (0xa80283,0xa8028a,0xa8028e):
        step(m,pc,())
    edge=step(m,0xa80291,(),branch=True)
    ok=edge==m.a.bv(0xa80297,64)
    m.require(ok==(limit==m.a.bv(16,64)),"wire capacity guard does not establish approved width")
    m.require(m.a.lor([m.a.lnot(ok),plain==m.a.bv(26,64)]),"delivered backing width")


def worker_slot(image):
    # On a successful read r+34 == approved_limit+34. Signed v2 approval
    # supplies 16. Replay the resulting lengths, keeping logical used/status
    # independent of the three Vec words at every subsequent move.
    m=machine(image,0xa70db0,0xa83f3c)
    for addr,target in {**image.relative,**image.irelative}.items():
        m.put(addr,8,target)
    def reg(name):
        return m.get(name)
    def word(addr):
        return m.fixed(m.mem(addr,8))
    def vec(addr):
        return tuple(word(addr+i) for i in (0,8,16))
    def returned(value=None):
        nxt=m.ret()
        if value is not None:
            m.setreg("rax",value)
        return nxt
    m.setreg("rdi",STATE)
    m.put(STATE+0x20+0x128,4,1052)
    m.put(STATE+0x20+0x12c,4,16)
    m.put(STATE+8,8,SLOT)
    m.put(SLOT+8,8,2**64-1)
    allocs={}
    backing=None
    labels=None
    plaintext=None
    qualifier_pcs=[]
    stores=((STACK-0x1800,STACK),(OUTPUT,OUTPUT+0x10000),(SLOT,SLOT+64))
    pc=WORKER
    while pc!=PUBLISH:
        require(WORKER<=pc<WORKER+image.sizes[WORKER],"worker escaped on successful delivery")
        site=pc
        pc=step(m,pc,stores)
        if WORKER<=pc<WORKER+image.sizes[WORKER]:
            continue
        dest=reg("rdi") if pc not in (0xa846ad,0xde8840) else None
        if pc==0xdc04c0: # standard memcpy on disjoint buffers
            src,width=reg("rsi"),reg("rdx")
            require(width in (0x130,0x148,0x123),"different worker copy width")
            m.cpu.setConcreteMemoryAreaValue(dest,m.cpu.getConcreteMemoryAreaValue(src,width))
            pc=returned(dest)
        elif pc==NEW or pc==0xa846a8:
            size=reg("rsi") if pc==NEW else dest
            data=OUTPUT+0x1000*(len(allocs)+1)
            allocs[data]=size
            if pc==NEW:
                for off,val in ((0,size),(8,data),(16,size)):
                    m.put(dest+off,8,val)
                if site==0xa729ce:
                    require(size==26,"wrong plaintext allocation")
                    backing=(size,data,size)
            pc=returned(dest if pc==NEW else data)
        elif pc==SEND:
            # Only the successful state discriminant feeds this path.
            m.put(dest+0x12b,1,0)
            pc=returned()
        elif pc==READ:
            sp=reg("rsp")
            require((reg("r8"),allocs[reg("rcx")])==(50,50),"wire width")
            require((word(sp+16),word(sp+24))==backing[1:],"read received different mutable plaintext slice")
            require((allocs[reg("r9")],word(sp+8))==(30,30),"scratch width")
            for offset in range(26):
                m.arbitrary(backing[1]+offset)
            plaintext=[m.mem(backing[1]+offset) for offset in range(26)]
            m.put(dest,1,3)  # Delivered(status,used); arbitrary words below.
            m.arbitrary(dest+1)
            for offset in range(8):
                m.arbitrary(dest+8+offset)
            labels=[m.mem(dest+8+offset) for offset in range(8)]+[m.mem(dest+1)]
            pc=returned()
        elif pc==CONSTRUCT:
            src=reg("rsi")
            require(backing and vec(src)==backing,"constructor lost the original backing")
            # check_allocation and constructor cover the linked success bodies.
            # The constructor permits only status<=3, 10<=used<=len, and
            # used==10 for non-complete statuses; these are Delivered's bounds.
            for off,value in zip((0,8,16),backing):
                m.put(dest+off,8,value)
            used=m.cpu.getRegisterAst(m.r.rcx)
            status=m.cpu.getRegisterAst(m.r.dl)
            for j,label in enumerate(labels[:-1]):
                byte=m.a.extract(8*j+7,8*j,used)
                m.require(byte==label,"different delivered logical width")
                m.assign(dest+24+j,byte)
            m.require(status==labels[-1],"different delivered status")
            m.assign(dest+32,status)
            pc=returned(dest)
        elif pc==0xa84698:
            require(dest!=backing[1] and allocs.pop(dest)==reg("rsi"),"freed live response or wrong allocation extent")
            pc=returned()
        elif pc==0xa83f30:
            require(vec(dest)==backing,"qualifier received different response")
            outer=reg("rsp")
            continuation=word(outer)
            # Generalize the captured admission independently of the decrypted
            # record and logical length. All four linked qualifier bodies may
            # write only to their private frames; loads and PCs must be fixed.
            m.cpu.symbolizeRegister(m.r.sil)
            entries=(0xa83f30,0xa7c720,0xa70db0,0xa82d40)
            while pc!=continuation:
                require(any(base<=pc<base+image.sizes[base] for base in entries),
                        "qualifier escaped linked bodies")
                qualifier_pcs.append(pc)
                pc=step(m,pc,((outer-0x100,outer),))
        elif pc==PUBLISH:
            require(dest==SLOT and vec(reg("rsi"))==backing,"worker changed published backing")
            m.equal(reg("rsi")+24,labels,"worker changed used/status")
        elif pc in (0xa846ad,0xde8840):
            pc=returned(0)
        else:
            raise ValueError(f"unknown worker call {site:x} -> {pc:x}")
    require(allocs=={backing[1]:26},"other surviving worker buffer")
    # Replay publication on the ordinary initially empty, unpoisoned mutex.
    # The clock result selects eligibility only; its fixed successful value is
    # independent of the vector words. Collect after the actual slot stores.
    while pc!=0xa7317e:
        require(PUBLISH<=pc<PUBLISH+image.sizes[PUBLISH],"publication escaped")
        site=pc
        pc=step(m,pc,stores)
        if site==0xa71ac2:
            require(pc==0xde5b00 and reg("rdi")==1,"unexpected publication clock")
            pc=returned(0)
    require(reg("rax")==0 and word(SLOT)==0,"publication failed or slot not released")
    require(vec(SLOT+8)==backing,"mutex lost the backing")
    m.equal(SLOT+32,labels,"mutex lost used/status")
    # Reads of cutoff_ready never consume the slot; check_scope verifies the
    # joined reader uses the captured slot and propagates all three words.
    # Recreate the successful join continuations on the coordinator's distinct
    # stack. The mutex just consumed is run's own +0x18 slot. The saved sret
    # pointers are the ones checked at scope, run and request entry in helpers.
    arc=STATE+0x4000
    m.put(arc,8,1)
    m.put(SCOPE_FRAME+8,8,arc)
    m.put(SCOPE_FRAME+0x78,8,OUTPUT)
    for base,locals_size,successor in ((SCOPE_FRAME,0x1e8,0xa7f87a),
                                       (COORD,0x1d8,0xa7fc98),
                                       (REQUEST_FRAME,0x168,END)):
        m.put(base+locals_size,8,OUTPUT) # saved callee-preserved rbx
        m.put(base+locals_size+48,8,successor)
    m.setreg("rsp",SCOPE_FRAME-8)
    m.put(SCOPE_FRAME-8,8,0xa78cfc)
    m.setreg("rdi",SCOPE_FRAME+0x80)
    m.setreg("rsi",SLOT)
    m.setreg("r15",0)
    stores=stores+((SCOPE_FRAME-0x180,REQUEST_FRAME+0x1a0),(arc,arc+0x28))
    pc=TAKE
    while pc!=END:
        require(TAKE<=pc<TAKE+image.sizes[TAKE] or 0xa78870<=pc<=0xa78d3d
                or 0xa7f87a<=pc<=0xa7f9a1 or 0xa7fa6d<=pc<=0xa7fcab,
                f"joined return escaped ordinary path at {pc:x}")
        site=pc
        pc=step(m,pc,stores)
        if site==0xa78c31:
            require(pc==0xa82d00 and reg("rdi")==SCOPE_FRAME+8,"incorrect scoped Arc drop")
            pc=returned()
        elif site in (0xa7f98a,0xa7fc9b):
            require(pc==0xde8840,"different descriptor cleanup")
            pc=returned(0)
    require(reg("rax")==OUTPUT and vec(OUTPUT)==backing and word(SLOT+8)==2**64-1,
            "scoped return changed backing or kept ownership")
    m.equal(OUTPUT+24,labels,"scoped return changed used/status")
    m.equal(backing[1],plaintext,"scoped return changed authenticated plaintext")
    return qualifier_pcs


def check(path):
    image=Image(path)
    require(sha256(image.data).hexdigest()==DIRECT_CLIENT,"different direct client")
    helpers(path)
    limit_guard(image)
    qualifier_pcs=worker_slot(image)
    for replay,pc,original,modified in [
        (limit_guard,0xa80291,"0f859a020000","0f849a020000"), # invert authenticated width guard
        (worker_slot,0xa729c2,"4883c30a","4883c309"), # change fixed plaintext overhead
        (worker_slot,0xa70db1,"488b5710","488b5718"), # select qualifier path with logical used length
        (worker_slot,0xa72a79,"488b442470","488b442480"), # use Delivered logical n as the Vec length
        (worker_slot,0xa71ce0,"0f104b10","0f104b08"), # publish the wrong length / used fields
        (worker_slot,0xa7f47e,"410f104610","410f104618"), # take length instead of pointer
        (worker_slot,0xa78c11,"4c896308","4c896310")]: # return pointer in wrong output field
        changed=substitute(image,pc,bytes.fromhex(original),bytes.fromhex(modified))
        try:
            replay(changed)
        except ValueError:
            continue
        raise ValueError(f"accepted changed response representation at {pc:x}")
    qualifier_hash=sha256(b"".join(pc.to_bytes(8,"little") for pc in qualifier_pcs)).hexdigest()
    require(len(qualifier_pcs)==103 and qualifier_hash=="1ba15c47e95da92721ff6e6293b421fa826d70466f26a6554b59e567e5e166e5",
            "different enrolled worker qualification schedule")
    return {"approved_response_limit":16,"wire_bytes":50,"plaintext_capacity":26,"plaintext_initialized":26,
            "worker_qualifier_instructions":len(qualifier_pcs),
            "worker_qualifier_pc_sha256":qualifier_hash}


if __name__=="__main__":
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument("client",type=Path)
    print(json.dumps(check(args.parse_args().client),indent=2))
