"""Replay the measured receipt reader through established VSOCK recvmsg and peer shutdown."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import zlib

from hardening import need
from kernel_dequeue import ACQUIRE, BASE, BUFFER, COPY, FREE, HEAD, HEADER, HERE, LOCK, Machine, PACKET, RELEASE, SOCKET, STATE, STOP, TEXT, Text
from stream_route import SLOTS, SYSCALL, kernel_return, reach, reg, set_expr

TABLE=TEXT+0x199c360
FILE_SOCKET=BUFFER+0x10000
DATA=BUFFER+0x20000
CONTROL=BUFFER+0x30000
WAIT=BUFFER+0x40000
TASK=BUFFER+0x50000
KSTACK=BASE+0x800000
REGS=BUFFER+0x60000
FILE=BUFFER+0x61000
OPS=TEXT+0xeb94a0
INFINITE=2**63-1


def load_bytes(elf,address,size):
    phoff=struct.unpack_from('<Q',elf,32)[0]
    stride,count=struct.unpack_from('<HH',elf,54)
    for i in range(count):
        kind,_,off,va,_,extent,_,_=struct.unpack_from('<II6Q',elf,phoff+i*stride)
        if kind==1 and va<=address and address+size<=va+extent:
            return elf[off+address-va:off+address-va+size]
    raise ValueError('missing kernel load range')


def shutdown(m):
    # The already attributed control packet runs while the reader is off CPU.
    # Its task has a separate stack. Restore the suspended ABI after it returns.
    saved={r:reg(m,r) for r in ('rsp','rbp','rbx','r12','r13','r14','r15')}
    m.setreg('rsp',KSTACK-0x10000)
    m.put(KSTACK-0x10000,8,STOP)
    m.setreg('rdi',SOCKET)
    m.setreg('rsi',CONTROL)
    m.put(CONTROL+0xc0,8,CONTROL+256)
    m.put(CONTROL+256+0x1e,2,4)
    m.put(CONTROL+256+0x20,4,2)
    reach(m,TEXT+0x9f8220,TEXT+0x9f8310)
    need(m.get('rdi')==SOCKET and m.fixed(m.mem(SOCKET+0x49c,4))==2,'different peer send shutdown')
    # State-change callback on this socket wakes an eligible reader.
    m.step(TEXT+0x9f8310)
    reach(m,m.ret(),FREE)
    need(m.get('rdi')==CONTROL,'released a different control packet')
    reach(m,m.ret(),STOP)
    for r,v in saved.items():
        set_expr(m,r,v)


def deliver(m,start,count):
    # The sleeping reader has released the socket. Enqueue one attributed
    # RW packet before resuming it. Reuse the skb only after its retirement.
    need(m.fixed(m.mem(HEAD,8))==HEAD and m.fixed(m.mem(STATE+0x24,4))==0,
         'packet arrival before previous retirement')
    saved={r:reg(m,r) for r in ('rsp','rbp','rbx','r12','r13','r14','r15')}
    for addr,size,value in ((PACKET+0xc0,8,HEADER),(PACKET+0xc8,8,DATA+start),(PACKET+0x70,4,count),
                           (HEADER+0x18,4,count),(HEADER+0x1e,2,5),(HEADER+0x20,4,0)):
        m.put(addr,size,value)
    m.setreg('rsp',KSTACK-0x10000)
    m.put(KSTACK-0x10000,8,STOP)
    m.setreg('rdi',SOCKET)
    m.setreg('rsi',PACKET)
    pc=TEXT+0x9f8220
    for _ in range(200):
        if pc==STOP:
            break
        if pc in (ACQUIRE,RELEASE):
            need(m.get('rdi')==LOCK,'different incoming lock')
            pc=m.ret()
        elif pc==TEXT+0x9f18e7:
            need(m.get('rdi')==SOCKET,'different readable socket')
            m.step(pc)
            pc=m.ret()
        else:
            pc=m.step(pc)
    else:
        raise ValueError('incoming packet did not return')
    need(m.fixed(m.mem(HEAD,8))==PACKET and m.fixed(m.mem(STATE+0x24,4))==count,
         'wrong queued packet')
    for r,v in saved.items():
        set_expr(m,r,v)


class Pending(Exception):
    """The reader reached the same kernel sleep cut after a spurious wake."""


class Stream:
    def __init__(self,code,table,wire,before,late,arrivals,hold_open,symbolic):
        self.m=m=Machine(code)
        self.wire=wire
        self.late=late
        self.arrivals=list(arrivals)
        self.closed=False
        queued=0 if arrivals else len(wire)
        self.sleep_count=0
        self.trace=[]
        self.credits=[]
        self.cursor=0
        self.hold_open=hold_open
        self.symbolic=symbolic
        m.cpu.setConcreteMemoryAreaValue(TABLE,table[0])
        m.cpu.setConcreteMemoryAreaValue(OPS,table[1])
        if wire:
            m.cpu.setConcreteMemoryAreaValue(DATA,wire)
            if symbolic:
                for i in range(4,len(wire)):
                    m.arbitrary(DATA+i)
        for addr,size,value in (
                (FILE_SOCKET+0x18,8,SOCKET),(FILE_SOCKET+0x20,8,OPS),(FILE_SOCKET+16,8,FILE),
                (FILE+0xb0,8,TEXT+0xe93ca0),(FILE+0xc8,8,FILE_SOCKET),(SOCKET+0x28,8,TEXT+0x199c060),
                (SOCKET+0x12,1,1),(SOCKET+0x202,2,1),(SOCKET+0x300,8,TABLE),
                (SOCKET+0x128,8,WAIT),(0x23940,8,TASK),(SOCKET+0x250,8,INFINITE),
                (SOCKET+0xbc,4,1),(SOCKET+0x4a8,8,262144),(SOCKET+0x4c0,8,STATE),
                (STATE+0x28,4,262144),(STATE+0x24,4,queued),(STATE+0x1c,4,before),
                (STATE+0x20,4,before),(HEAD,8,PACKET if queued else HEAD),
                (HEAD+8,8,PACKET if queued else HEAD),(PACKET,8,HEAD),(PACKET+8,8,HEAD),
                (STATE+0x40,4,int(bool(queued))),(PACKET+0xc8,8,DATA),
                (PACKET+0xc0,8,HEADER),(PACKET+0x70,4,len(wire)),(HEADER+0x18,4,len(wire))):
            m.put(addr,size,value)
        if not late:
            shutdown(m)
            self.closed=True

    def receive(self,demand,destination):
        m=self.m
        m.setreg('rsp',KSTACK)
        m.put(KSTACK,8,STOP)
        m.setreg('rdi',REGS)
        m.setreg('rsi',45)
        for offset,value in ((0x70,42),(0x68,destination),(0x60,demand),(0x38,0),(0x48,0),(0x40,0)):
            m.put(REGS+offset,8,value)
        start=self.cursor
        result=bytearray()
        iterator=None
        suspended=None
        pc=TEXT+0x1de0
        for _ in range(1500):
            if pc==STOP:
                break
            if pc==TEXT+0x30db40:
                need(m.get('edi')==42,'different fd lookup')
                pc=m.ret()
                m.setreg('rax',FILE)
                continue
            if pc==TEXT+0x4cc2d0:
                # The socket security hook permits the ordinary read.
                need(m.get('rdi')==FILE_SOCKET and m.get('edx')==demand and m.get('ecx')==0,
                     'different authorized receive')
                iterator=m.get('rsi')+16
                need(m.fixed(m.mem(iterator+16,8))==destination and
                     m.fixed(m.mem(iterator+24,8))==demand,'different user buffer import')
                pc=m.ret()
                m.setreg('rax',0)
                continue
            if pc in (ACQUIRE,RELEASE):
                need(m.get('rdi')==LOCK,'different receive lock')
            elif pc in (TEXT+0x776280,TEXT+0x776510):
                need(m.get('rdi')==SOCKET,'different socket lock')
            elif pc in (TEXT+0xe3db0,TEXT+0xe30f0):
                need(m.get('rdi')==WAIT,'different wait queue')
            elif pc==TEXT+0xa37b30:
                need(self.late and not self.closed and m.get('rdi')==INFINITE
                     and m.fixed(m.mem(STATE+0x24,4))==0,'unexpected socket sleep')
                # Alternate a spurious wake and an external event. The actual
                # wait helper rechecks socket state on every resumption.
                self.sleep_count+=1
                if self.hold_open and not self.arrivals:
                    # The task and socket are unchanged at each return from a
                    # spurious wake. Compare the waiting function's live inputs.
                    bp=m.get('rbp')
                    state=([m.get(r) for r in ('rsp','rbp','rbx','r12','r13','r14','r15')],
                           [m.fixed(m.mem(bp+off,8)) for off in (-0x40,-0x38,-0x30)],
                           self.cursor,len(result),list(self.credits))
                    if suspended is not None:
                        need(suspended==state and len(result)==0,'different resumed wait state')
                        raise Pending()
                    suspended=state
                if not self.hold_open and self.sleep_count%2==0:
                    if self.arrivals:
                        deliver(m,self.cursor,self.arrivals.pop(0))
                    else:
                        need(self.cursor==len(self.wire),'shutdown before scheduled data')
                        shutdown(m)
                        self.closed=True
                pc=m.ret()
                m.setreg('rax',INFINITE)
                continue
            elif pc==COPY:
                n=m.get('rsi')
                need(m.get('rdx')==iterator and m.get('rdi')==DATA+self.cursor
                     and 0<n<=len(self.wire)-self.cursor and self.cursor-start+n<=demand,'different receive slice')
                remaining=m.fixed(m.mem(iterator+24,8))
                offset=m.fixed(m.mem(iterator+8,8))
                need(offset==len(result) and n<=remaining and m.fixed(m.mem(iterator+16,8))==destination,
                     'different iterator cursor')
                reach(m,pc,TEXT+0x571a30)
                need((m.get('rdi'),m.get('rsi'),m.get('rcx'))==
                     (destination+offset,DATA+self.cursor,n),'different user copy operands')
                reach(m,TEXT+0x571a30,TEXT+0x9f70d2)
                need(m.get('rax')==n and m.fixed(m.mem(iterator+8,8))==offset+n and
                     m.fixed(m.mem(iterator+24,8))==remaining-n,'different completed user copy')
                if self.symbolic:
                    equal_bytes=[m.mem(destination+offset+i)==m.mem(DATA+self.cursor+i) for i in range(n)]
                    m.require(m.a.land(equal_bytes) if n>1 else equal_bytes[0],'different symbolic receipt prefix')
                result.extend(m.cpu.getConcreteMemoryAreaValue(destination+offset,n))
                self.cursor+=n
                pc=TEXT+0x9f70d2
                continue
            elif pc==FREE:
                need(m.get('rdi')==PACKET,'released different receive head')
            elif pc==TEXT+0x9f6990:
                need(m.get('rdi')==SOCKET and m.fixed(m.mem(m.get('rsi')+30,2))==6,'different credit packet')
                self.credits.append(m.fixed(m.mem(STATE+0x1c,4)))
            else:
                pc=m.step(pc)
                continue
            pc=m.ret()
        else:
            raise ValueError('recvmsg did not return')
        data=bytes(result)
        need(data==self.wire[start:self.cursor] and m.get('rax')==len(data),'recvmsg lost copied bytes')
        self.trace.append([demand,len(data)])
        return data


def worker(service,code,table,wire,response,before,late,arrivals=(),hold_open=False,symbolic=False):
    stream=Stream(code,table,wire,before,late,arrivals,hold_open,symbolic)
    m=Machine(service)
    for slot,target in SLOTS.items():
        m.put(slot,8,target)
    wrapper=BUFFER
    owner=BUFFER+16
    frame=BUFFER+0x200000
    m.put(wrapper,8,owner)
    m.put(owner,4,42)
    m.cpu.setConcreteMemoryAreaValue(frame,response)
    m.setreg('rsp',BASE)
    m.put(BASE,8,STOP)
    m.setreg('rdi',wrapper)
    m.setreg('rsi',frame)
    m.setreg('rdx',len(response))
    digest=hashlib.sha256(response[4:]).digest()
    reference=BUFFER+0x400000
    m.cpu.setConcreteMemoryAreaValue(reference,digest)
    if symbolic:
        for i in range(32):
            m.arbitrary(reference+i)
    pc=0x1b5e0
    for _ in range(1000):
        if pc==STOP:
            break
        if pc==SYSCALL:
            need((m.get('rax'),m.get('rdi'),m.get('r10'),m.get('r8'),m.get('r9'))==(45,42,0,0,0),
                 'different receipt syscall')
            dest=m.get('rsi')
            start=stream.cursor
            demand=m.get('rdx')
            try:
                data=stream.receive(demand,dest)
            except Pending:
                need(hold_open and stream.cursor==len(wire),'unexplained pending receipt')
                return dict(reads=stream.trace,pending_demand=demand,credits=stream.credits,confirmed=None)
            if data:
                m.cpu.setConcreteMemoryAreaValue(dest,data)
                if symbolic:
                    # Instantiate the kernel's proved byte equalities in the
                    # service's separate Triton context with the same digest.
                    for i in range(len(data)):
                        if start+i>=4:
                            m.assign(dest+i,m.mem(reference+start+i-4))
            pc=kernel_return(m,m.a.bv(len(data),64))
        elif pc==0x21f70:
            need(m.get('rsi')==frame+4 and m.get('rdx')==len(response)-4,'different hashed response')
            for i in range(32):
                m.assign(m.get('rdi')+i,m.mem(reference+i))
            pc=m.ret()
        else:
            pc=m.step(pc)
    else:
        raise ValueError('receipt routine did not return')
    expected=wire==bytes.fromhex('00000020')+hashlib.sha256(response[4:]).digest()
    need(m.get('al')==int(expected),'different service confirmation')
    return dict(reads=stream.trace,sleeps=stream.sleep_count,credits=stream.credits,confirmed=expected)


def return_precedence(code):
    # Result arbitration is shared by a normal exit, a negative dequeue and
    # termination of a receive wait. Socket errors are positive errno values.
    for has_error in (False,True):
        for local_shutdown in (False,True):
            m=Machine(code)
            a=m.a
            m.setreg('r12',SOCKET)
            count=a.zx(33,a.extract(30,0,a.variable(m.cpu.symbolizeRegister(m.r.r14))))
            set_expr(m,'r14',count)
            reason=a.extract(31,0,a.variable(m.cpu.symbolizeRegister(m.r.rax)))
            error=a.zx(1,a.extract(30,0,a.variable(m.cpu.symbolizeRegister(m.r.rcx))))
            error=a.ite(error==0,a.bv(1,32),error) if has_error else a.bv(0,32)
            for i in range(4):
                m.assign(SOCKET+0x220+i,a.extract(8*i+7,8*i,error))
            m.put(SOCKET+0x26c,1,int(local_shutdown))
            reach(m,TEXT+0x9f1837,TEXT+0x9f184e)
            empty=-error if has_error else (a.bv(0,32) if local_shutdown else reason)
            expected=a.ite(count==0,empty,a.extract(31,0,count))
            m.require(reg(m,'eax')==expected,'different stopped receive result')


def mutations(code,service,table,wire,response,before):
    rejected=[]
    for offset,expected,replacement,why in (
            (0x9f184c,0x4f,0x4e,'different stopped receive result'),
            (0x9f82ef,2,1,'different peer send shutdown'),
            (0x9f14f6,2,1,'unexpected socket sleep'),
            (0x9f17e3,1,0x29,'recvmsg lost copied bytes'),
            (0x57309b+2,0x71,0x61,'different completed user copy')):
        original=code.data
        need(original[offset]==expected,'different mutation origin')
        code.data=original[:offset]+bytes([replacement])+original[offset+1:]
        try:
            if offset==0x9f184c:
                return_precedence(code)
            else:
                worker(service,code,table,wire[:35],response,before,False)
        except ValueError as exc:
            if str(exc)!=why:
                raise
        else:
            raise ValueError('accepted '+why)
        finally:
            code.data=original
        rejected.append(why)
    return rejected


def check(kernel,service_file):
    sha=lambda data:hashlib.sha256(data).hexdigest()
    pred=HERE/'kernel-dequeue-evidence.json'
    confirm=HERE/'receipt-confirm-evidence.json'
    archive=HERE/'packet-session-evidence.json'
    queue=json.loads(pred.read_bytes())
    raw=kernel.read_bytes()
    service=service_file.read_bytes()
    need(sha(raw)==queue['kernel_sha256'] and sha(service)==queue['service_sha256']
         ==json.loads(confirm.read_bytes())['service_sha256'],'different measured operands')
    start=((raw[0x1f1] or 4)+1)*512
    offset,length=struct.unpack_from('<II',raw,0x248)
    elf=zlib.decompress(raw[start+offset:start+offset+length],31)
    need(sha(elf)==queue['elf_sha256'],'different measured ELF')
    code=Text(elf)
    table=(load_bytes(elf,TABLE,0xd8),load_bytes(elf,OPS,0x98))
    import packet_session as ps
    selector=Machine(code)
    selector.setreg('rsp',KSTACK)
    selector.setreg('rsi',FILE_SOCKET)
    selector.put(FILE_SOCKET+4,2,1)
    reach(selector,TEXT+0x9f3990,TEXT+0x9f1010)
    need(selector.fixed(selector.mem(FILE_SOCKET+32,8))==OPS,'different stream operations table')
    capture=ps.ARCHIVE/'public-frames.bin'
    session=json.loads(archive.read_bytes())
    need(sha(capture.read_bytes())==session['session']['archive_sha256'][capture.name],'different receipt archive')
    frames=ps.session.returns.frames(capture.read_bytes())
    response,wire=(bytes.fromhex(f['wire_hex']) for f in frames[5:7])
    need(len(wire)==36 and wire==bytes.fromhex('00000020')+hashlib.sha256(response[4:]).digest(),'different digest')
    before=session['transport']['before_receipt']
    return_precedence(code)
    rejected=mutations(code,service,table,wire,response,before)
    symbolic_cases=0
    for n in range(37):
        for hold in ((False,True) if n<36 else (False,)):
            result=worker(service,code,table,wire[:n],response,before,True,hold_open=hold,symbolic=True)
            expected=None if hold else n==36
            need(result['confirmed']==expected,'symbolic digest changed receipt outcome')
            symbolic_cases+=1
    results=[]
    for n in range(37):
        for late in (False,True):
            actual=worker(service,code,table,wire[:n],response,before,late)
            need(actual['confirmed']==(n==36) and actual['sleeps']==(2 if late and n<36 else 0)
                 and actual['credits']==([before+n] if n else []),'different prefix outcome')
            if n==35:
                need(actual['reads']==[[4,4],[32,31],[1,0]] and actual['credits']==
                     [session['transport']['final_remote_credit']],'different captured receipt frontier')
                results.append(actual)
    held=None
    for n in range(36):
        actual=worker(service,code,table,wire[:n],response,before,True,hold_open=True)
        need(actual['pending_demand']==(4-n if n<4 else 36-n) and actual['confirmed'] is None,
             'different pending receipt cursor')
        if n==35:
            held=actual
    fragmented=0
    for n in range(1,37):
        for cut in range(1,n+1):
            pieces=[cut,n-cut] if cut<n else [n]
            actual=worker(service,code,table,wire[:n],response,before,True,pieces,symbolic=True)
            expected_credits=[before+cut] if n==cut else [before+cut,before+n]
            need(actual['confirmed']==(n==36) and actual['credits']==expected_credits
                 and actual['sleeps']==2*(len(pieces)+int(n<36)), 'different fragmented receipt outcome')
            fragmented+=1
    return dict(rejected_changes=rejected,kernel_sha256=sha(raw),service_sha256=sha(service),captured_prefix_schedules=results,
                symbolic_digest_cases=symbolic_cases+fragmented,open_prefix_schedules=36,captured_prefix_open=held,
                prequeued_schedules=74,delayed_arrival_schedules=fragmented,inputs_sha256={str(p.relative_to(HERE)):sha(p.read_bytes()) for p in
                    (Path(__file__).resolve(),pred,confirm,archive,HERE/'kernel_dequeue.py',HERE/'kernel_core.py',HERE/'entropy.py',HERE/'stream_route.py',
                     HERE/'hardening.py',HERE/'packet_session.py',capture)})


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('kernel',type=Path)
    p.add_argument('service',type=Path)
    args=p.parse_args()
    print(json.dumps(check(args.kernel,args.service),indent=2,sort_keys=True))
