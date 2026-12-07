"""Execute the selected client's nonempty transport opening from its received frame."""
from client_application_verdict import FRAME_COMPLETE, OPEN, OPEN_RETURN, Response, bytes_le

SET, DECRYPT, COPY = 0x514518, 0x514534, 0x56c2f0
DETACHED, COMPARE, STREAM = 0x516d58, 0x516efc, 0x51736c
VTABLE = 0x5f0d50
DROP = 0x5163d8


def fixed(s, address, n, flags):
    data = s.static(address, n, flags)
    s.t.setConcreteMemoryAreaValue(address, data)
    s.initialized.update(range(address, address+n))
    s.immutable.update(range(address, address+n))
    return data


class Transport(Response):
    def ins(self):
        pc=self.word('pc').evaluate()
        if pc!=0x56c480:
            return super().ins()
        from triton import Instruction
        inst=Instruction(pc,self.static(pc,4,5))
        self.t.disassembly(inst)
        if inst.getDisassembly()!='dup v0.16b, w1' or bytes(inst.getOpcode())!=bytes.fromhex('200c014e'):
            raise ValueError('memset byte-replication instruction changed')
        self.steps.append(pc)
        self.add('DUP instruction address',self.word('pc'),pc)
        low=self.a.extract(7,0,self.word('x1'))
        self.reg(self.r.q0,self.a.concat([low]*16))
        self.start(pc+4)
        return inst

    def access(self, m, write):
        # Model the last 16 bytes at the *symbolic* wire length. A fixed
        # offset from the witness allocation would artificially fix the length.
        region = self.locate(m.getAddress(),m.getSize())
        if write and hasattr(self,'write_windows'):
            if not any(base.evaluate() <= m.getAddress() and m.getAddress()+m.getSize() <= base.evaluate()+count
                       for base,count in self.write_windows):
                raise ValueError('MAC changed memory outside its authenticated-state and scratch contract')
        if write and region and region.name in ('original_received_ciphertext','private_destination'):
            raise ValueError('unexpected store to payload outside a modeled bulk transfer')
        for pointer, length in getattr(self,'variable_reads',()):
            delta=m.getAddress()-pointer.evaluate()
            if not write and 0 <= delta and delta+m.getSize() <= length:
                self.add('exact symbolic source in block or tail',m.getLeaAst(),pointer+self.bv(delta))
                return
        if hasattr(self,'tag'):
            offset = m.getAddress() - self.tag.evaluate()
            if not write and 0 <= offset and offset+m.getSize() <= 16:
                self.add('incoming tag at symbolic ciphertext boundary',m.getLeaAst(),self.tag+self.bv(offset))
                return
        super().access(m, write)


def route(image, equal):
    s = Transport(image, stack_bytes=0x1800, sp_offset=0xd00)
    sp, a = s.sp, s.a
    at = lambda n: sp+s.bv(n)
    wire = s.place('original_received_ciphertext', 61466)
    dst = s.place('private_destination',61450,True)
    result = s.place('private_client_result',24,True)
    sock = s.place('same_connected_socket',4)
    obj = s.place('cipher_object',32,True)
    n = s.symbol('complete_wire_length',57)
    size = n-s.bv(16)
    maximum = s.symbol('approved_response_maximum',700,32)
    s.domain.extend([a.bvuge(n,s.bv(26)), a.bvule(n,a.zx(32,maximum)+s.bv(26)), a.bvule(maximum,s.bv(61440,32))])
    index = s.symbol('arbitrary_payload_index',3)
    s.domain.append(a.bvult(index,size))
    s.tag = wire+size
    supplied = s.arbitrary('received_tag_',16)
    computed = [s.symbol('computed_tag_'+str(i),v.evaluate() ^ int(not equal and i==7),8) for i,v in enumerate(supplied)]
    tags_equal = a.land([a.equal(c,t) for c,t in zip(computed,supplied,strict=True)])
    s.domain.append(tags_equal if equal else a.lnot(tags_equal))
    # The external ciphertext and the final result are independent byte arrays.
    cipher_octet = s.symbol('ciphertext_at_arbitrary_index',0x51,8)
    stream_octet = s.symbol('counter_one_keystream_at_arbitrary_index',0x91,8)
    state = s.arbitrary('awaiting_',312)
    state[0xb8:0xc0] = bytes_le(s,obj,8)
    state[0xc0:0xc8] = list(VTABLE.to_bytes(8,'little'))
    state[0x129],state[0x12a] = s.bv(0,8),s.bv(0,8)
    state[0x134:0x138] = bytes_le(s,maximum,4)
    s.write(at(0x30),state)
    s.words(at(0x10),dst)
    s.words(at(0x28),result)
    s.write(s.tag,supplied)
    s.write(wire+index,[cipher_octet])
    s.put(x21=wire,x22=sock,x23=n,x24=at(0x30),x25=a.zx(32,maximum),x29=at(0x3e0))
    for offset,target in [(32,SET),(48,DECRYPT)]:
        if int.from_bytes(fixed(s,VTABLE+offset,8,6),'little') != target:
            raise ValueError('selected cipher vtable mismatch')
    s.start(FRAME_COMPLETE)
    s.until(OPEN)
    s.args('original client open call',at(0x318),at(0x2b8),0,at(-33),0,wire,n,dst)
    s.bytes_at('originating receive key',at(0x2b8),state[0x28:0x48])
    s.bytes_at('exact private output capacity',s.word('sp'),bytes_le(s,size,8))
    bank={k:s.word(k) for k in ['sp',*(f'x{i}' for i in range(19,31))]}
    s.until(SET)
    s.args('install original receive key',obj,at(0x2b8))
    s.until(DECRYPT)
    outer_result=s.word('sp')
    s.args('decrypt complete protected response',obj,0,at(-33),0,wire,n,dst,size)
    s.add('Snow result in adapter frame',s.word('x8'),outer_result)
    s.bytes_at('installed receive key',obj,state[0x28:0x48])
    s.until(COPY)
    outer=s.word('sp')
    s.args('copy just the ciphertext',dst,wire,size)
    s.bytes_at('original ciphertext at arbitrary index',wire+index,[cipher_octet])
    s.ordinary('396-byte exact musl copy',DECRYPT+104)
    s.put(x0=dst)
    s.write(outer+s.bv(449),s.arbitrary("cursor_struct_padding_",3))
    s.write(dst+index,[cipher_octet])
    for reg,value in dict(x25=obj,x26=0,x27=outer+s.bv(132),x28=outer+s.bv(320),x29=outer+s.bv(512)).items():
        s.add('selected key derivation pre '+reg,s.word(reg),value)
    key=state[0x28:0x48]
    s.bytes_at('block-zero input key',obj,key)
    s.until(STREAM)
    s.args('key stream from zero plaintext',outer+s.bv(320),outer+s.bv(464),32)
    sigma=list(b'expand 32-byte k')
    s.bytes_at('block-zero sigma and original key',outer+s.bv(320),sigma+key+[0]*16)
    s.bytes_at('fresh key stream cursor',outer+s.bv(448),[0])
    s.bytes_at('zero block for authenticator',outer+s.bv(464),[0]*32)
    # Execute the selected block-zero scalar/bulk instructions and key initializer.
    s.until(DECRYPT+564,limit=12000)
    poly=s.read(outer+s.bv(132),56)
    s.until(DETACHED)
    ctx=outer+s.bv(132)
    s.args('authenticate copied ciphertext and received suffix',ctx,at(-33),0,dst,size,s.tag)
    s.bytes_at('preserved initialized Poly1305 state',ctx,poly)
    s.bytes_at('fresh counter-one key and nonce',ctx+s.bv(56),sigma+key+[1]+[0]*15)
    s.bytes_at('fresh payload stream cursor',ctx+s.bv(184),[0])
    s.bytes_at('snapshot before authentication',dst+index,[cipher_octet])
    s.until(0x516e60)
    s.add('no associated-data blocks',s.word('x23'),0)
    # This is the remaining numerical Poly1305 loop contract: padded ciphertext
    # from X21, the (0,len) length block and finalization with the initialized
    # key. Its normal ABI preserves the five named registers and saved bank.
    s.add('MAC original ciphertext copy base',s.word('x21'),dst)
    s.add('MAC input length',s.word('x20'),size)
    s.add('MAC authenticator',s.word('x19'),ctx)
    s.add('MAC supplied tag pointer',s.word('x22'),s.tag)
    # Preserve the actual stack row saved by the detached prologue. The MAC
    # owns bytes [SP,SP+80), not the saved GPRs above it.
    mac_sp=s.word('sp')
    actual=s.word('x29')-s.bv(16)
    s.add('MAC tag local',actual,mac_sp+s.bv(64))
    for j in range(80): s.initialized.discard(mac_sp.evaluate()+j)
    s.havoc('ciphertext_mac')
    for i in (23,24,25,26,27,28):
        s.put(**{f'x{i}':s.symbol('post_mac_register_'+str(i),0xc100+i)})
    s.write(ctx+s.bv(36),s.arbitrary('post_mac_accumulator_',20))
    s.write(actual,computed)
    s.start(COMPARE)
    s.until(STREAM,0x5170b0,limit=600)
    if equal:
        s.add('equal full tags authorize payload stream',s.word('pc'),STREAM)
        s.args('in-place counter-one decrypt',ctx+s.bv(56),dst,size)
        s.ordinary('fresh nonempty payload keystream',0x5170b0)
        s.write(ctx+s.bv(104),s.arbitrary('post_payload_counter_',4))
        s.write(ctx+s.bv(120),s.arbitrary('post_payload_cache_and_cursor_',65))
        s.write(dst+index,[cipher_octet^stream_octet])
    else:
        s.add('different full tags bypass payload stream',s.word('pc'),0x5170b0)
    s.until(DROP)
    s.args('retire payload cipher state',ctx+s.bv(56))
    s.until(OPEN+120)
    s.bytes_at('Snow result discriminant',outer_result,[0 if equal else 1])
    if equal: s.bytes_at('Snow returned exact plaintext length',outer_result+s.bv(8),bytes_le(s,size,8))
    else: s.bytes_at('Snow authentication error',outer_result+s.bv(1),[6])
    s.until(SET)
    s.args('retire receive key in same object',obj,0x22e340)
    s.until(OPEN_RETURN)
    s.bytes_at('receive key retired',obj,[0]*32)
    s.add('adapter Boolean tag result',s.word('x0'),int(equal))
    if equal: s.add('public authenticated length',s.word('x1'),size)
    for reg in bank: s.add('original public adapter bank '+reg,s.word(reg),bank[reg])
    s.bytes_at('original wire unchanged',wire+index,[cipher_octet])
    s.bytes_at('final payload byte at arbitrary index',dst+index,[cipher_octet^stream_octet if equal else cipher_octet])
    return s.result()
