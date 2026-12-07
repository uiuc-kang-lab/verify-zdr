"""The linked client's response validation, public receipt attempt and private result."""
from first_flight_client import wire
from triton import Instruction

FRAME_COMPLETE = 0x3842D8
OPEN = 0x5137D0
OPEN_RETURN = 0x3857A0
DROP = 0x38266C
DIGEST = 0x38EFA4
WRITE = 0x382964
SEND = 0x533B48
CLEAR = 0x5139AC
INNER_RET = 0x384314
RET = 0x38420C


class Response(wire.Wire):
    # Triton 1.0rc4 does not preserve the literal flags on a skipped CCMP.
    # These are the four linked conditional comparisons in the receive path.
    def ins(self):
        pc = self.word('pc').evaluate()
        entries = {0x3842e0: ('ccmp w23, #0x1a, #0, hs','w23',26,0,'hs'),
                   0x385748: ('ccmp x9, x8, #2, ls','x9','x8',2,'ls'),
                   0x38574c: ('ccmp x4, x10, #0, ls','x4','x10',0,'ls'),
                   0x3857c8: ('ccmp x22, #0xa, #4, ne','x22',10,4,'ne')}
        if pc not in entries:
            return super().ins()
        text, left, right, fallback, cc = entries[pc]
        ins = Instruction(pc, self.static(pc,4,5))
        self.t.disassembly(ins)
        if ins.getDisassembly() != text:
            raise ValueError('changed conditional compare')
        self.steps.append(pc)
        self.add('conditional compare PC',self.word('pc'),pc)
        x = self.word(left)
        bits = x.getBitvectorSize()
        y = self.bv(right,bits) if isinstance(right,int) else self.word(right)
        delta = x-y
        zero, one = self.bv(0,1),self.bv(1,1)
        c, z = self.a.equal(self.word('c'),one),self.a.equal(self.word('z'),one)
        enabled = {'hs':c,'ls':self.a.lor([self.a.lnot(c),z]),'ne':self.a.lnot(z)}[cc]
        def sign(expr):
            return self.a.extract(bits-1,bits-1,expr)
        flags = [sign(delta),self.a.ite(self.a.equal(x,y),one,zero),self.a.ite(self.a.bvuge(x,y),one,zero),sign((x^y)&(x^delta))]
        for j,(name,flag) in enumerate(zip('nzcv',flags,strict=True)):
            self.reg(getattr(self.r,name),self.a.ite(enabled,flag,self.bv((fallback>>(3-j))&1,1)))
        self.start(pc+4)
        return ins


def bytes_le(s, expr, count):
    return [s.a.extract(i*8+7,i*8,expr) for i in range(count)]


def decision(image, case, io='complete'):
    s = Response(image, stack_bytes=0xa00, sp_offset=0x180)
    sp = s.sp
    at = lambda n: sp+s.bv(n)
    wirebuf = s.place('original_received_ciphertext',61466)
    plain = s.place('private_plaintext',61450,True)
    result = s.place('private_client_result',24,True)
    sock = s.place('same_connected_socket',4)
    n0 = 26 if case=='status' else 23 if case=='too_short' else 888 if case=='too_long' else 41
    n = s.symbol('complete_frame_length',n0)
    maximum = s.symbol('approved_maximum_response',700,32)
    s.domain.extend([s.a.bvuge(n,s.bv(1)),s.a.bvule(n,s.bv(61466)),s.a.bvule(maximum,s.bv(61440,32))])
    limit = s.a.zx(32,maximum)+s.bv(26)
    if case == 'too_short':
        s.domain.append(s.a.bvult(n,s.bv(26)))
    elif case == 'too_long':
        s.domain.append(s.a.bvugt(n,limit))
    else:
        s.domain.extend([s.a.bvuge(n,s.bv(26)),s.a.bvule(n,limit)])
    state = s.arbitrary('awaiting_',312)
    expected_id = state[:8]
    state[0x129], state[0x12a] = s.bv(0,8),s.bv(0,8)
    state[0x134:0x138] = bytes_le(s,maximum,4)
    s.write(at(0x30),state)
    s.words(at(0x10),plain)
    s.words(at(0x28),result)
    s.put(x21=wirebuf,x22=sock,x23=n,x24=at(0x30),x25=s.a.zx(32,maximum),x29=at(0x3e0))
    saved = [s.symbol(f'saved_{i}', 0x850900+i) for i in range(12)]
    saved_d8 = s.symbol('saved_d8', 0x777777)
    s.words(at(0x3d0),saved_d8)
    s.words(at(0x3e0),*saved)
    s.start(FRAME_COMPLETE)
    outer_length_error = case in ('too_short','too_long')
    a = s.a
    accepted = case in ('complete','status')
    chain = []
    if outer_length_error:
        s.until(DROP,OPEN,DIGEST,WRITE)
        s.add('outside response length guard',s.word('pc'),DROP)
        s.args('drop original Awaiting owner',at(0x38))
        s.ordinary('drop returned channel',0x38428c)
        error = 4
    else:
        s.until(OPEN,DROP)
        s.add('valid fresh response reaches public open',s.word('pc'),OPEN)
        s.args('public open on the received ciphertext',at(0x318),at(0x2b8),0,sp-s.bv(33),0,wirebuf,n,plain)
        s.bytes_at('actual receive key',s.word('x1'),state[0x28:0x48])
        s.bytes_at('exact output capacity on Open stack',s.word('sp'),bytes_le(s,n-s.bv(16),8))
        s.ordinary('selected client public open',OPEN_RETURN)
        auth = case != 'tag_reject'
        wrong_count = case == 'wrong_count'
        reported = s.symbol('open_count',n0-17 if wrong_count else n0-16)
        if auth:
            cmp = a.equal(reported,n-s.bv(16))
            s.domain.append(a.lnot(cmp) if wrong_count else cmp)
        s.put(x0=int(auth),x1=reported)
        head = s.arbitrary('authenticated_header_',10)
        kind = s.symbol('authenticated_type',7 if case=='kind' else 2,8)
        status_sample = 5 if case=='reserved_status' else 2 if case in ('error_body','status') else 0
        status = s.symbol('authenticated_status',status_sample,8)
        head[0],head[9] = kind,status
        id_index = int(case[2:]) if case.startswith('id') else None
        for j,b in enumerate(expected_id):
            head[j+1] = s.symbol('authenticated_id_'+str(j),b.evaluate() ^ int(id_index==j),8)
        eqid = [a.equal(head[j+1],expected_id[j]) for j in range(8)]
        type_ok = a.equal(kind,s.bv(2,8))
        status_ok = a.bvule(status,s.bv(3,8))
        complete = a.equal(status,s.bv(0,8))
        empty = a.equal(n,s.bv(26))
        body_ok = a.lor([complete,empty])
        valid = a.land([type_ok,status_ok,body_ok,*eqid])
        if auth and not wrong_count:
            if case == 'kind':
                s.domain.append(a.lnot(type_ok))
            elif case == 'reserved_status':
                s.domain.extend([type_ok,a.lnot(status_ok)])
            elif case == 'error_body':
                s.domain.extend([type_ok,status_ok,a.lnot(body_ok)])
            elif id_index is not None:
                s.domain.extend([type_ok,status_ok,body_ok,*eqid[:id_index],a.lnot(eqid[id_index])])
            elif accepted:
                s.domain.extend([valid,complete if case=='complete' else a.lnot(complete)])
            else:
                raise ValueError('unknown case')
            s.claims.append(('structural acceptance iff actual production predicate', valid if accepted else a.lnot(valid)))
        s.write(plain,head)
        if not auth:
            s.until(CLEAR,DROP)
            s.add('invalid tag reaches clear',s.word('pc'),CLEAR)
            s.args('failed open clears private destination',at(0x318),plain,n-s.bv(16))
            s.ordinary('clear private destination',0x385870)
        s.until(DROP,DIGEST,WRITE)
        s.add('drop consumed Awaiting channel before result',s.word('pc'),DROP)
        s.args('drop moved channel',at(0x298))
        s.ordinary('drop used channel',0x385880)
        s.until(INNER_RET,DIGEST,WRITE)
        s.add('returned to original request',s.word('pc'),INNER_RET)
        s.add('private validation tag',s.word('x0'),int(not accepted))
        error = 1 if not auth else 2
        s.add('private validation status',s.word('x1'),a.zx(56,status) if accepted else error)
        if accepted:
            s.until(DIGEST)
            s.args('digest original ciphertext and tag',wirebuf,n)
            destination = s.word('x8')
            s.add('receipt digest return pointer',destination,at(0x290))
            digest = s.arbitrary('digest_of_received_ciphertext_',32)
            s.ordinary('SHA256 of original wire',0x384348)
            s.write(destination,digest)
            s.until(WRITE)
            s.args('attempt one framed receipt',sock,destination)
            s.bytes_at('public receipt equals ciphertext digest',s.word('x1'),digest)
            chain.extend(['sha256(ciphertext)','write_frame(digest,32)'])
            s.until(SEND)
            s.args('first receipt socket write',sock,sp-s.bv(0x40)+s.bv(0x1c),4)
            s.bytes_at('receipt big endian length',s.word('x1'),b'\0\0\0\x20')
            # The two phases of the 32-byte writer are proved below for every
            # prefix. Here instantiate its two ordinary return possibilities.
            s.ordinary('completed header send',0x3829b8)
            s.put(x0=0,x1=4)
            s.until(0x3829ec)
            s.until(SEND)
            s.args('wire sends digest only',sock,destination,32)
            s.bytes_at('all 32 original digest bytes',s.word('x1'),digest)
            s.ordinary('last body socket write',0x3829fc)
            s.put(x0=0,x1=32 if io=='complete' else 0)
            s.until(0x384354)
            s.add('actual receipt writer result',s.word('x0'),255 if io=='complete' else 3)
            error = 3
    s.until(RET,DIGEST,WRITE,SEND)
    s.add('no extra digest or network effect before original RET',s.word('pc'),RET)
    s.ins()
    s.add('original caller return',s.word('pc'),saved[1])
    s.add('restored original stack',s.word('sp'),at(0x440))
    for i,reg in enumerate((29,30,28,27,26,25,24,23,22,21,20,19)):
        s.add('restored x'+str(reg),s.word('x'+str(reg)),saved[i])
    s.add('restored d8',s.word('d8'),saved_d8)
    if accepted and io=='complete':
        s.bytes_at('successful private return',result,[0])
        s.bytes_at('authenticated private status',result+s.bv(8),[status])
        s.bytes_at('authenticated private record size',result+s.bv(16),bytes_le(s,n-s.bv(16),8))
    else:
        s.bytes_at('terminal private error',result,[1,error])
    return s.result() | {'public_calls':chain}


def awaiting_owner(image):
    """Bind the caller's request ID and Established receive key to its later Awaiting layout."""
    from capstone import Cs, CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN
    s=Response(image,stack_bytes=0xa00,sp_offset=0x180)
    sp=s.sp
    at=lambda n:sp+s.bv(n)
    id_ptr=s.place('request_identifier',8)
    expected=s.arbitrary('request_id_',8)
    s.write(id_ptr,expected)
    transport=s.arbitrary('sealed_request_channel_',304)
    maximum=s.symbol('approved_maximum',61440,32)
    transport[291]=s.bv(0,8)
    transport[300:304]=bytes_le(s,maximum,4)
    s.write(at(0x290),transport)
    stream=s.place('borrow_of_TcpStream',8)
    socket=s.place('socket',4)
    s.words(stream,socket)
    s.put(x2=id_ptr)
    s.start(0x383f94)
    s.ins()
    s.add('incoming request ID argument',s.word('x27'),id_ptr)
    # Covers even loop backedges in the intervening request-body copy. Any
    # called routine returns with the AAPCS64 X27 preserved on this path.
    decoder=Cs(CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN)
    decoder.detail=True
    lo,hi=0x383f98,0x3840d4
    code=list(decoder.disasm(s.static(lo,hi-lo,5),lo))
    if len(code)!=(hi-lo)//4 or any({i.reg_name(r) for r in i.regs_access()[1]} & {'w27','x27'} for i in code):
        raise ValueError('request identifier changes before it is saved in Awaiting')
    n=s.symbol('sealed_request_length',32)
    s.put(x0=n,x28=n,x20=stream,x19=at(0x290))
    s.start(0x3840b4)
    s.until(0x384144)
    s.bytes_at('expected ID in Awaiting from actual request',at(0x30),expected)
    s.bytes_at('sealed channel in Awaiting',at(0x38),transport[:291])
    s.bytes_at('receive key from Established channel',at(0x58),transport[32:64])
    s.bytes_at('response policy in Awaiting',at(0x164),bytes_le(s,maximum,4))
    s.add('same borrowed socket',s.word('x22'),socket)
    return s.result() | {'id_preserving_instructions':len(code)}
