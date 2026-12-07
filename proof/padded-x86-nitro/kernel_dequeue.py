"""Check the ordinary receive-queue iteration in the measured x86 Nitro kernel."""
import argparse
import hashlib
import json
import lzma
from pathlib import Path
import struct
import zlib

from triton import SOLVER_STATE

from hardening import need
from kernel_core import TEXT, Text
from stream_route import BASE, BUFFER, HERE, STOP, Machine, reach, reg, set_expr

SOCKET, STATE, MESSAGE, PACKET, NEXT, HEADER = (BUFFER+n*4096 for n in range(6))
HEAD = STATE+0x30
LOCK = STATE+12
ACQUIRE, RELEASE, COPY, PULL, FREE = (TEXT+i for i in (0xa38da0,0xa38e30,0x573030,0x77ab80,0x781f60))


def path(code, short_copy=False, successor=False):
    m=Machine(code)
    a=m.a
    m.setreg('rsp',BASE)
    m.put(BASE,8,STOP)
    m.setreg('rdi',SOCKET)
    m.setreg('rsi',MESSAGE)
    m.setreg('rcx',0)  # worker recv flags
    m.put(SOCKET+0x4c0,8,STATE)
    m.put(HEAD,8,PACKET)
    m.put(PACKET+8,8,HEAD)
    after=NEXT if successor else HEAD
    m.put(PACKET,8,after)
    m.put(after+8,8,PACKET)
    m.put(PACKET+0xc0,8,HEADER)
    m.put(PACKET+0x74,4,0)  # no nonlinear fragment bytes
    # Symbolic packet length, source address, request and prior progress.
    for ptr,size in ((PACKET+0x70,4),(PACKET+0xc8,8),(HEADER+0x18,4),
                     (STATE+0x24,4),(STATE+0x1c,4),(STATE+0x40,4)):
        for i in range(size):
            m.arbitrary(ptr+i)
    length=a.zx(32,m.mem(PACKET+0x70,4))
    data=m.mem(PACKET+0xc8,8)
    advertised=m.mem(HEADER+0x18,4)
    queued=m.mem(STATE+0x24,4)
    forwarded=m.mem(STATE+0x1c,4)
    packets=m.mem(STATE+0x40,4)
    request=a.zx(33,a.extract(30,0,a.variable(m.cpu.symbolizeRegister(m.r.rdx))))
    set_expr(m,'rdx',request)
    guard=a.land([a.bvugt(request,a.bv(0,64)),a.bvugt(length,a.bv(0,64))])

    def check(predicate, reason):
        m.require(a.lor([a.lnot(guard),predicate]),reason)

    def feasible():
        _,status,_=m.cpu.getModel(guard,status=True)
        need(status==SOLVER_STATE.SAT,'unreachable dequeue proof case')

    def branch(offset,target):
        m.step(TEXT+offset,False)
        check(reg(m,'rip')==TEXT+target,'different dequeue branch '+hex(offset))

    def run(start,end):
        reach(m,TEXT+start,TEXT+end)

    run(0x9f7280,0x9f7010)
    reach(m,TEXT+0x9f7010,ACQUIRE)
    need(m.get('rdi')==LOCK,'different queue lock')
    reach(m,m.ret(),TEXT+0x9f706d)
    branch(0x9f706d,0x9f7085)
    run(0x9f7085,0x9f708f)
    need(m.get('r14')==PACKET and m.get('r12')==0,'different initial queue head or count')
    # Induction cut at a nonempty head. Tail appends preserve the unread
    # prefix, including when the tail and the head are the same packet.
    prior=a.zx(33,a.extract(30,0,a.variable(m.cpu.symbolizeRegister(m.r.r12))))
    set_expr(m,'r12',prior)
    guard=a.land([guard,a.bvult(prior,request)])
    room=request-prior
    chunk=a.ite(a.bvult(length,room),length,room)
    reach(m,TEXT+0x9f708f,RELEASE)
    check(reg(m,'rbx')==chunk,'different FIFO slice')
    need(m.get('rdi')==LOCK,'unlocked a different queue')
    reach(m,m.ret(),TEXT+0x9f70c3)
    branch(0x9f70c3,0x9f70c9)
    reach(m,TEXT+0x9f70c9,COPY)
    check(a.land([reg(m,'rdi')==data,reg(m,'rsi')==chunk,reg(m,'rdx')==MESSAGE+16]),
          'different FIFO slice')
    pc=m.ret()
    copied=a.variable(m.cpu.symbolizeRegister(m.r.rax))
    if short_copy:
        guard=a.land([guard,a.bvult(copied,chunk)])
        feasible()
        reach(m,pc,TEXT+0x9f70d9)
        branch(0x9f70d9,0x9f71cf)
        # The dequeue reports only previously committed chunks.
        run(0x9f71cf,0x9f71a4)
        run(0x9f71a4,0x9f7358)
        reach(m,TEXT+0x9f7358,STOP)
        check(reg(m,'rax')==a.ite(prior==0,a.bv(2**64-14,64),prior),'different copy fault count')
        check(a.land([m.mem(PACKET+0xc8,8)==data,a.zx(32,m.mem(PACKET+0x70,4))==length,
                      m.mem(HEAD,8)==PACKET]),'short copy advanced the queue')
        return

    set_expr(m,'rax',chunk)
    reach(m,pc,TEXT+0x9f70d9)
    branch(0x9f70d9,0x9f70df)
    reach(m,TEXT+0x9f70df,ACQUIRE)
    need(m.get('rdi')==LOCK,'relocked a different queue')
    # On reacquisition, another receiver-side enqueue may have coalesced
    # bytes at the end of this skb. It can also have linked a successor.
    for i in range(4):
        m.arbitrary(PACKET+0x70+i)
    latest=a.zx(32,m.mem(PACKET+0x70,4))
    guard=a.land([guard,a.bvuge(latest,length)])
    reach(m,m.ret(),PULL)
    check(a.land([reg(m,'rdi')==PACKET,a.zx(32,reg(m,'esi'))==chunk,
                  reg(m,'r12')==prior+chunk]),'different pull or byte count')
    # Linear skb; skb_pull checks both remaining length and fragment length.
    run(0x77ab80,0x77ab89)
    branch(0x77ab89,0x77ab8b)
    run(0x77ab8b,0x77ab93)
    branch(0x77ab93,0x77ab95)
    run(0x77ab95,0x9f70fa)
    check(a.land([a.zx(32,m.mem(PACKET+0x70,4))==latest-chunk,
                  m.mem(PACKET+0xc8,8)==data+chunk]),'different remaining FIFO slice')
    m.step(TEXT+0x9f70fa,False)
    check(reg(m,'rip')==a.ite(latest==chunk,a.bv(TEXT+0x9f7100,64),a.bv(TEXT+0x9f7074,64)),
          'removed partially consumed head')
    # A coalesced head can retain data even with demand still outstanding.
    saved=guard
    guard=a.land([saved,a.bvugt(latest,chunk)])
    feasible()
    run(0x9f7074,0x9f707b)
    m.step(TEXT+0x9f707b,False)
    check(reg(m,'rip')==a.ite(prior+chunk==request,a.bv(TEXT+0x9f7154,64),a.bv(TEXT+0x9f7081,64)),
          'different partial-head continuation')
    check(m.mem(HEAD,8)==PACKET,'partial head not retained')
    guard=a.land([guard,a.bvult(prior+chunk,request)])
    feasible()
    run(0x9f7081,0x9f708f)
    need(m.get('r14')==PACKET,'lost coalesced head')
    guard=a.land([saved,latest==chunk])
    feasible()
    reach(m,TEXT+0x9f7100,FREE)
    check(a.land([m.mem(HEAD,8)==after,m.mem(after+8,8)==HEAD,m.mem(PACKET,8)==0,
                  m.mem(PACKET+8,8)==0,m.mem(STATE+0x24,4)==queued-advertised,
                  m.mem(STATE+0x1c,4)==forwarded+advertised,m.mem(STATE+0x40,4)==packets-1,
                  reg(m,'rdi')==PACKET,reg(m,'rsi')==2]),'different FIFO unlink or accounting')
    reach(m,m.ret(),TEXT+0x9f714e)
    m.step(TEXT+0x9f714e,False)
    check(reg(m,'rip')==a.ite(a.bvult(prior+chunk,request),a.bv(TEXT+0x9f7081,64),
                             a.bv(TEXT+0x9f7154,64)),'different next iteration')
    run(0x9f7081,0x9f7089)
    need(m.get('r14')==after,'selected a different successor')
    run(0x9f7089,0x9f708f if successor else 0x9f7154)


def enqueue(code,case):
    # Start with a data packet already attributed to an established stream.
    m=Machine(code)
    a=m.a
    incoming=BUFFER+0x6000
    incoming_hdr=BUFFER+0x7000
    tail_data=HEADER+256
    m.setreg('rsp',BASE)
    m.setreg('rdi',SOCKET)
    m.setreg('rsi',incoming)
    m.put(SOCKET+0x4c0,8,STATE)
    m.put(incoming+0xc0,8,incoming_hdr)
    m.put(incoming_hdr+0x1e,2,5)
    m.put(PACKET+0xc0,8,HEADER)
    m.put(PACKET+0xc8,8,tail_data)
    m.put(PACKET+0x74,4,0)
    m.put(HEADER+0x20,4,0)
    m.put(incoming_hdr+0x20,4,0)
    m.put(incoming+0xc8,8,BUFFER+0x8000)
    # Small incoming payloads exercise coalescing; larger packets always link.
    m.arbitrary(incoming_hdr+0x18)
    raw=m.mem(incoming_hdr+0x18,1)
    n=a.zx(25,a.extract(6,0,raw))+1
    if case=='large':
        n=n+128
    for i in range(4):
        val=a.extract(i*8+7,i*8,n)
        m.assign(incoming_hdr+0x18+i,val)
        m.assign(incoming+0x70+i,val)
    old=a.zx(1,a.extract(30,0,a.variable(m.cpu.symbolizeRegister(m.r.eax))))
    for i in range(4):
        val=a.extract(i*8+7,i*8,old)
        m.assign(PACKET+0x70+i,val)
        m.assign(HEADER+0x18+i,val)
        m.assign(STATE+0x24+i,val)
        m.assign(PACKET+0xb8+i,a.extract(i*8+7,i*8,old+256))
    m.put(PACKET+0xbc,4,2**32-1)
    m.put(STATE+0x28,4,0 if case=='drop' else 2**32-1)
    first=HEAD if case=='empty' else PACKET
    if first==HEAD:
        m.put(STATE+0x24,4,0)
    initial_queue=m.mem(STATE+0x24,4)
    m.put(HEAD,8,first)
    m.put(HEAD+8,8,first)
    m.put(STATE+0x40,4,0 if case=='empty' else 1)
    if first!=HEAD:
        m.put(first,8,HEAD)
        m.put(first+8,8,HEAD)
    reach(m,TEXT+0x9f8220,ACQUIRE)
    need(m.get('rdi')==LOCK,'different enqueue lock')
    pc=m.ret()
    if case=='merge':
        reach(m,pc,TEXT+0xa2d2d0)
        m.require(a.land([reg(m,'rdi')==tail_data+a.zx(32,old),reg(m,'rdx')==a.zx(32,n),
                          reg(m,'rsi')==BUFFER+0x8000,m.mem(PACKET+0x70,4)==old+n,
                          m.mem(PACKET+0xb8,4)==old+256+n,m.mem(PACKET+0xc8,8)==tail_data]),
                  'different coalesced payload extent')
        pc=m.ret()  # memcpy copies exactly the specified initialized bytes
    reach(m,pc,RELEASE)
    need(m.get('rdi')==LOCK,'different enqueue unlock')
    if case in ('empty','large'):
        need(m.get('r12')==incoming and m.fixed(m.mem(HEAD+8,8))==incoming
             and m.fixed(m.mem(first,8))==incoming and m.fixed(m.mem(incoming+8,8))==first
             and m.fixed(m.mem(incoming,8))==HEAD
             and m.fixed(m.mem(STATE+0x40,4))==(1 if first==HEAD else 2),
             'different FIFO append')
    else:
        need(m.fixed(m.mem(HEAD,8))==first and m.fixed(m.mem(HEAD+8,8))==first
             and m.fixed(m.mem(STATE+0x40,4))==1,'changed FIFO membership')
        reach(m,m.ret(),FREE)
        need(m.get('rdi')==incoming,'released a different incoming packet')
    m.require(m.mem(STATE+0x24,4)==(initial_queue if case=='drop' else initial_queue+n),'different enqueue credit')
    m.require(m.mem(HEADER+0x18,4)==(old+n if case=='merge' else old),'different coalesced header length')


def dispatch(code,elf):
    # Read the slot from its measured ELF load segment. Registration runs
    # after a successful workqueue allocation and before driver registration.
    table=TEXT+0x199c360
    phoff=struct.unpack_from('<Q',elf,32)[0]
    stride,count=struct.unpack_from('<HH',elf,54)
    slots=[]
    for i in range(count):
        kind,_,off,va,_,size,_,_=struct.unpack_from('<II6Q',elf,phoff+i*stride)
        if kind==1 and va<=table+0x50 and table+0x58<=va+size:
            slots.append(struct.unpack_from('<Q',elf,off+table+0x50-va)[0])
    need(slots==[TEXT+0x9f7280],'different virtio dequeue slot')
    m=Machine(code)
    m.setreg('rsp',BASE)
    reach(m,TEXT+0x1a5fce5,TEXT+0x9f0790)
    need(m.get('rdi')==table and m.get('esi')==2,'different registered virtio transport')
    # The established socket has selected the registered virtio transport.
    m.setreg('rsp',BASE)
    m.setreg('rdi',SOCKET)
    m.setreg('rsi',MESSAGE)
    m.setreg('ecx',0)
    total=m.a.variable(m.cpu.symbolizeRegister(m.r.rdx))
    m.put(SOCKET+0x300,8,table)
    m.put(table+0x50,8,slots[0])
    reach(m,TEXT+0x9f16a0,TEXT+0x9f16dc)
    consumed=m.a.variable(m.cpu.symbolizeRegister(m.r.r14))
    reach(m,TEXT+0x9f17b3,slots[0])
    m.require(reg(m,'rdx')==total-consumed,'different remaining recvmsg demand')
    need((m.get('rdi'),m.get('rsi'),m.get('ecx'))==(SOCKET,MESSAGE,0),'different dequeue operands')


def credit_exit(code,case):
    # Resume at the common positive exit, with the stack frame that the two
    # measured entries construct. Socket/transport counters use u32 wrap.
    m=Machine(code)
    m.setreg('rsp',BASE)
    m.put(BASE,8,STOP)
    m.setreg('rdi',SOCKET)
    m.setreg('rsi',MESSAGE)
    m.setreg('rcx',0)
    m.put(SOCKET+0x4c0,8,STATE)
    reach(m,TEXT+0x9f7280,ACQUIRE)
    m.ret()
    copied=m.a.variable(m.cpu.symbolizeRegister(m.r.r12))
    for ptr in (STATE+0x1c,STATE+0x20,STATE+0x24,STATE+0x28,SOCKET+0xbc):
        for i in range(4):
            m.arbitrary(ptr+i)
    current=m.mem(STATE+0x1c,4)
    last=m.mem(STATE+0x20,4)
    queued=m.mem(STATE+0x24,4)
    capacity=m.mem(STATE+0x28,4)
    low=m.mem(SOCKET+0xbc,4)
    threshold=m.a.ite(low==0,m.a.bv(1,32),low)
    small=m.a.bvule(last+capacity-current,m.a.bv(65535,32))
    scarce=m.a.bvult(queued,threshold)
    guards=[current==last,m.a.land([current!=last,small]),
            m.a.land([current!=last,m.a.lnot(small),scarce]),
            m.a.land([current!=last,m.a.lnot(small),m.a.lnot(scarce)])]
    guard=guards[case]
    _,status,_=m.cpu.getModel(guard,status=True)
    need(status==SOLVER_STATE.SAT,'unreachable credit case')
    def edge(pc,dst):
        m.step(TEXT+pc,False)
        m.require(m.a.lor([m.a.lnot(guard),reg(m,'rip')==TEXT+dst]),'different credit decision')
    reach(m,TEXT+0x9f7154,RELEASE)
    need(m.get('rdi')==LOCK,'credit exit unlocked different queue')
    reach(m,m.ret(),TEXT+0x9f718e)
    edge(0x9f718e,0x9f71a4 if case==0 else 0x9f7190)
    if case:
        reach(m,TEXT+0x9f7190,TEXT+0x9f719d)
        edge(0x9f719d,0x9f720f if case==1 else 0x9f719f)
        if case!=1:
            reach(m,TEXT+0x9f719f,TEXT+0x9f71a2)
            edge(0x9f71a2,0x9f720f if case==2 else 0x9f71a4)
    if case in (1,2):
        reach(m,TEXT+0x9f720f,TEXT+0x9f6990)
        info=m.get('rsi')
        need(m.get('rdi')==SOCKET and m.fixed(m.mem(info+8,8))==SOCKET
             and m.fixed(m.mem(info+30,2))==6,'different credit update operation')
        reach(m,m.ret(),TEXT+0x9f71a4)
    reach(m,TEXT+0x9f71a4,STOP)
    m.require(reg(m,'rax')==copied,'different dequeue return count')


def stamp(code):
    # Returning allocation supplied an skb and the selected transport state.
    m=Machine(code)
    m.setreg('rbp',BASE)
    m.setreg('rsp',BASE-256)
    m.setreg('r15',STATE)
    m.setreg('rax',PACKET)
    m.put(BASE-0x30,8,LOCK)
    m.put(PACKET+0xc0,8,HEADER)
    for i in range(4):
        m.arbitrary(STATE+0x1c+i)
        m.arbitrary(STATE+0x28+i)
    current=m.mem(STATE+0x1c,4)
    capacity=m.mem(STATE+0x28,4)
    reach(m,TEXT+0x9f6aad,ACQUIRE)
    need(m.get('rdi')==LOCK,'different advertised credit lock')
    reach(m,m.ret(),RELEASE)
    m.require(m.a.land([m.mem(HEADER+0x28,4)==current,m.mem(STATE+0x20,4)==current,
                         m.mem(HEADER+0x24,4)==capacity]),'different advertised credit')
    need(m.get('rdi')==LOCK and m.get('r13')==PACKET,'different stamped packet')


def receipt_reads(code,wire,before,advertised):
    # Replay the service's header/body demands on this already queued prefix.
    # All kernel instructions between helper boundaries execute on one state.
    m=Machine(code)
    data=BUFFER+0x9000
    m.cpu.setConcreteMemoryAreaValue(data,wire)
    for addr,size,val in ((SOCKET+0x4c0,8,STATE),(STATE+0x28,4,262144),
                          (STATE+0x24,4,len(wire)),(STATE+0x1c,4,before),(STATE+0x20,4,before),
                          (HEAD,8,PACKET),(HEAD+8,8,PACKET),(PACKET,8,HEAD),(PACKET+8,8,HEAD),
                          (STATE+0x40,4,1),(PACKET+0xc8,8,data),(PACKET+0xc0,8,HEADER),
                          (PACKET+0x70,4,len(wire)),(HEADER+0x18,4,len(wire))):
        m.put(addr,size,val)
    credits=[]
    consumed=bytearray()
    counts=[]
    for demand in (4,32):
        m.setreg('rsp',BASE)
        m.put(BASE,8,STOP)
        m.setreg('rdi',SOCKET)
        m.setreg('rsi',MESSAGE)
        m.setreg('rdx',demand)
        m.setreg('rcx',0)
        pc=TEXT+0x9f7280
        for _ in range(300):
            if pc==STOP:
                break
            if pc in (ACQUIRE,RELEASE):
                need(m.get('rdi')==LOCK,'different replay lock')
            elif pc==COPY:
                need(m.get('rdx')==MESSAGE+16 and m.get('rdi')==data+len(consumed),'different receipt copy')
                count=m.get('rsi')
                need(0<count<=len(wire)-len(consumed),'copy exceeded queued receipt')
                consumed.extend(m.cpu.getConcreteMemoryAreaValue(m.get('rdi'),count))
                pc=m.ret()
                m.setreg('rax',count)
                continue
            elif pc==FREE:
                need(m.get('rdi')==PACKET,'different receipt packet release')
            elif pc==TEXT+0x9f6990:
                need(m.get('rdi')==SOCKET and m.fixed(m.mem(m.get('rsi')+30,2))==6,
                     'different receipt credit operation')
                credits.append(m.fixed(m.mem(STATE+0x1c,4)))
            else:
                pc=m.step(pc)
                continue
            pc=m.ret()
        else:
            raise ValueError('receipt dequeue did not return')
        counts.append(m.get('rax'))
        if demand==4:
            need(not credits and m.fixed(m.mem(HEAD,8))==PACKET and m.fixed(m.mem(STATE+0x1c,4))==before,
                 'credit advanced on partial receipt packet')
    need(counts==[4,31] and bytes(consumed)==wire and m.fixed(m.mem(HEAD,8))==HEAD
         and credits==[advertised],'receipt dequeue differs from captured credit')
    return counts


def captured_credit(code):
    import packet_session as ps
    evidence=HERE/'packet-session-evidence.json'
    recorded=json.loads(evidence.read_bytes())
    session=recorded['session']
    for name,digest in session['archive_sha256'].items():
        need(hashlib.sha256((ps.ARCHIVE/name).read_bytes()).hexdigest()==digest,'different packet archive')
    frames=ps.session.returns.frames((ps.ARCHIVE/'public-frames.bin').read_bytes())
    threads={int(p.name.split('.')[2]):lzma.decompress(p.read_bytes())
             for p in ps.ARCHIVE.glob('relay.trace.*.xz')}
    main,=[pid for pid,data in threads.items() if b'accept4(' in data]
    child,=threads.keys()-{main}
    text=(ps.ARCHIVE/'vsock-events.txt').read_text()
    observed=ps.packets(text,session['cid'],frames,{'REQUEST':main,'RW':child})
    need(observed==recorded['transport'],'different accepted stream')
    events=[]
    for line in text.splitlines():
        match=ps.PATTERN.fullmatch(line)
        if match:
            _,_,direction,sc,sp,dc,dp,n,op,_,_,credit,_=match.groups()
            parent=(str(observed['parent_cid']),str(observed['parent_port']))
            if ((dc,dp) if direction=='recv' else (sc,sp))==parent:
                events.append((direction,op,int(n),int(credit) if credit else None))
    before=observed['before_receipt']
    final=observed['final_remote_credit']
    sequence=[('alloc','RW',35,None),('recv','CREDIT_UPDATE',0,final),('alloc','SHUTDOWN',0,None)]
    need(final-before==35 and sum(events[i:i+3]==sequence for i in range(len(events)))==1,
         'different credited receipt prefix')
    wire=bytes.fromhex(frames[6]['wire_hex'])
    response=bytes.fromhex(frames[5]['wire_hex'])
    need(wire==bytes.fromhex('00000020')+hashlib.sha256(response[4:]).digest(),'different client receipt')
    counts=receipt_reads(code,wire[:35],before,final)
    return {'replayed_dequeue_returns':counts,'response_forward_count':before,'receipt_packet_bytes':35,
            'credit_before_parent_shutdown':final,'route':observed['parent_port']}


def check_kernel(kernel):
    sha=lambda b:hashlib.sha256(b).hexdigest()
    evidence=HERE/'kernel-core-evidence.json'
    route=HERE/'stream-route-evidence.json'
    pin=json.loads(evidence.read_bytes())
    service=json.loads(route.read_bytes())
    raw=kernel.read_bytes()
    need(sha(raw)==pin['kernel_sha256'] and service['service_sha256']==pin['service_sha256'],
         'different measured kernel or service')
    start=((raw[0x1f1] or 4)+1)*512
    offset,length=struct.unpack_from('<II',raw,0x248)
    elf=zlib.decompress(raw[start+offset:start+offset+length],31)
    need(sha(elf)==pin['elf_sha256'],'different decompressed kernel')
    code=Text(elf)
    dispatch(code,elf)
    stamp(code)
    observed=captured_credit(code)
    enqueue_cases=('empty','large','merge','drop')
    for case in enqueue_cases:
        enqueue(code,case)
    for case in range(4):
        credit_exit(code,case)
    path(code,short_copy=True)
    path(code)
    path(code,successor=True)
    rejected=[]
    for offset,old,new,reason in (
            (0x9f70a2,0x47,0x42,'different FIFO slice'),
            (0x77ab98,0x03,0x2b,'different remaining FIFO slice'),
            (0x9f70fb,0x85,0x84,'removed partially consumed head'),
            (0x9f71de,0x45,0x44,'different copy fault count'),
            (0x9f719d,0x76,0x72,'different credit decision'),
            (0x77ab3d,0x01,0x29,'different coalesced payload extent'),
            (0x9f6ad0,0x1c,0x20,'different advertised credit')):
        original=code.data
        need(original[offset]==old,'different mutation origin '+hex(offset))
        code.data=original[:offset]+bytes([new])+original[offset+1:]
        try:
            if offset==0x9f719d:
                credit_exit(code,1)
            elif offset==0x77ab3d:
                enqueue(code,'merge')
            elif offset==0x9f6ad0:
                stamp(code)
            else:
                path(code,short_copy=offset==0x9f71de)
        except ValueError as exc:
            if str(exc)!=reason:
                raise
        else:
            raise ValueError('accepted '+reason)
        finally:
            code.data=original
        rejected.append(reason)
    files=(Path(__file__).resolve(),evidence,route,HERE/'packet_session.py',HERE/'packet-session-evidence.json',HERE/'kernel_core.py',HERE/'entropy.py',
           HERE/'hardening.py',HERE/'stream_route.py')
    return dict(kernel_sha256=sha(raw),elf_sha256=sha(elf),service_sha256=pin['service_sha256'],
                dequeue_entry=hex(TEXT+0x9f7280),max_request=2**31-1,
                captured=observed,enqueue_cases=enqueue_cases,credit_cases=4,copy_fault_errno=14,rejected_changes=rejected,
                inputs_sha256={p.name:sha(p.read_bytes()) for p in files})


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('kernel',type=Path)
    print(json.dumps(check_kernel(parser.parse_args().kernel),indent=2,sort_keys=True))
