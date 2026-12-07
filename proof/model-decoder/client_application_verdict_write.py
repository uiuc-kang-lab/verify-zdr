"""The selected 32-byte receipt writer from either byte cursor through Linux sendto."""
from first_flight_client import FirstFlight, CLASSIFY, DEFAULT, HANDLERS, OS_SLOT, SVC
from client_application_verdict import WRITE, bytes_le


def write_step(image, phase, event, mode, callbacks):
    s = FirstFlight(image, callbacks)
    sp = s.sp
    sock = s.place('client_TcpStream', 4)
    payload = s.place('receipt_digest',32)
    digest = s.arbitrary('hash_of_received_wire_',32)
    s.write(payload,digest)
    fd = s.symbol('connected_fd',7,32)
    s.domain.append(s.a.bvule(fd,s.bv(0x7fffffff,32)))
    s.write(sock,bytes_le(s,fd,4))
    tls = s.place('musl_thread',208,True)
    s.write(tls+s.bv(44),bytes(4))
    s.write(tls+s.bv(48),[int(mode=='direct')])
    s.reg(s.r.tpidr_el0,tls+s.bv(200))
    s.put(x0=sock,x1=payload,x30=0x384354)
    bank = {f'x{i}':s.word(f'x{i}') for i in range(19,30)}
    s.start(WRITE)
    s.until(0x3829a8)
    header = sp-s.bv(0x40)+s.bv(0x1c)
    s.bytes_at('fixed receipt header',header,b'\0\0\0\x20')
    if phase=='body':
        # The complete header exits to 0x3829d0 with X19 = digest and X20 = socket.
        s.start(0x3829d0)
        s.until(0x3829ec)
    head, n, base, classified, branch, done = ((0x3829a8,4,header,0x3829bc,0x3829cc,0x3829d0) if phase=='header'
                            else (0x3829ec,32,payload,0x382a00,0x382a10,0x382a14))
    s.add('writer cursor at setup',s.word('x21'),0)
    s.add('writer extent',s.word('x22'),n)
    i=s.symbol('already_sent',1)
    s.domain.append(s.a.bvult(i,s.bv(n)))
    s.put(x21=i)
    mark=len(s.native_stores)
    s.until(SVC[mode])
    trap = SVC[mode]
    if s.static(trap,4,5) != bytes.fromhex('010000d4'):
        raise ValueError('wrong Linux send trap')
    s.add('Linux receipt sendto',s.word('x8'),206)
    s.args('send original digest or header suffix',s.a.zx(32,fd),base+i,s.bv(n)-i,0x4000,0,0)
    if event=='progress':
        count=s.symbol('kernel_consumed',1)
        s.domain.extend([s.a.bvugt(count,s.bv(0)),s.a.bvule(count,s.bv(n)-i)])
    elif event=='zero':
        count=s.bv(0)
    else:
        sample,lo,hi={'eintr':(4,4,4),'table_error':(32,1,122),'other_error':(123,123,4095)}[event]
        errno=s.symbol('kernel_errno',sample)
        s.domain.extend([s.a.bvuge(errno,s.bv(lo)),s.a.bvule(errno,s.bv(hi))])
        if event=='table_error':
            s.domain.append(s.a.distinct(errno,s.bv(4)))
        count=-errno
    s.put(x0=count)
    s.start(trap+4)
    if event not in ('progress','zero'):
        s.until(CLASSIFY)
        s.add('receipt errno through TLS',s.word('w0'),s.a.extract(31,0,errno))
        if event=='other_error':
            s.until(DEFAULT)
        else:
            s.ordinal_return(errno)
    s.until(classified)
    status=0 if event in ('progress','zero') else 1 if event=='eintr' else 2
    s.add('normalized write outcome',s.word('x0'),status)
    if status==0:
        s.add('normalized write count',s.word('x1'),count)
    else:
        s.bytes_at('error callback installed',s.bv(OS_SLOT),HANDLERS.to_bytes(8,'little'))
    if event=='progress':
        s.until(branch)
        s.ins()
        s.add('advance by actual progress',s.word('x21'),i+count)
        s.add('next receipt cursor',s.word('pc'),s.a.ite(s.a.equal(i+count,s.bv(n)),s.bv(done),s.bv(head)))
        s.claims.extend([('strict progress',s.a.bvugt(i+count,i)),('bounded progress',s.a.bvule(i+count,s.bv(n)))])
    elif event=='eintr':
        s.until(head,done,0x382a2c)
        s.add('interrupted receipt retries',s.word('pc'),head)
        s.add('interrupted cursor',s.word('x21'),i)
    else:
        s.until(0x384354,head,done)
        s.add('ordinary receipt failure returns',s.word('pc'),0x384354)
        s.add('terminal receipt I/O error',s.word('x0'),3)
        s.add('original SP restored',s.word('sp'),sp)
        for reg,v in bank.items():
            s.add('retained '+reg,s.word(reg),v)
    if event in ('eintr','progress'):
        for reg,v in {'sp':sp-s.bv(0x40),'x19':payload,'x20':sock,'x22':s.bv(n),'x23':header}.items():
            s.add('live receipt state '+reg,s.word(reg),v)
    s.bytes_at('unchanged digest',payload,digest)
    s.bytes_at('unchanged receipt header',header,b'\0\0\0\x20')
    for address,size in s.native_stores[mark:]:
        if sp.evaluate()-256<=address and address+size<=sp.evaluate()-64:
            continue
        if (address,size) not in {(tls.evaluate()+36,4),(OS_SLOT,8)}:
            raise ValueError('unexpected caller write during receipt')
    return s.result()
