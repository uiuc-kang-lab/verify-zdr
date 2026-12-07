"""Instantiate the original bulk and scalar block interfaces and verify the native tail XOR."""
from client_application_verdict import bytes_le
from client_response_open import Transport, STREAM


BULK, SCALAR, RETURN = 0x5169f0,0x5167b0,0x5170b0


class Payload(Transport):
    def ins(self):
        # Triton rc4 lacks the 8-byte encodings of ZIP1/UZP1. Decode only
        # these exact instructions and implement their byte lane definitions.
        pc=self.word('pc').evaluate()
        if pc==0x5175c4:
            from triton import Instruction
            inst=Instruction(pc,self.static(pc,4,5))
            self.t.disassembly(inst)
            if bytes(inst.getOpcode()).hex()!='60819f0d' or inst.getDisassembly()!='st1 {v0.s}[0], [x11], #4':
                raise ValueError('changed native scalar lane store')
            self.steps.append(pc)
            self.add('lane store instruction PC',self.word('pc'),pc)
            address=self.word('x11')
            offset=address.evaluate()-self.tail.evaluate()
            if not 0 <= offset <= self.count-4:
                raise ValueError('out-of-range 4-byte tail write')
            self.add('exact four-byte tail store address',address,self.tail+self.bv(offset))
            self.write(address,bytes_le(self,self.word('q0'),4))
            self.put(x11=address+self.bv(4))
            self.start(pc+4)
            return inst
        if pc not in (0x5175b4,0x5175b8,0x5175c0):
            return super().ins()
        from triton import Instruction
        inst=Instruction(pc,self.static(pc,4,5))
        self.t.disassembly(inst)
        v = 1 if pc==0x5175b8 else 0
        zipped = pc!=0x5175c0
        operation='zip1' if zipped else 'uzp1'
        expected=f'{operation} v{v}.8b, v{v}.8b, v{v}.8b'
        code={0x5175b4:'0038000e',0x5175b8:'2138010e',0x5175c0:'0018000e'}
        if inst.getDisassembly()!=expected or bytes(inst.getOpcode()).hex()!=code[pc]:
            raise ValueError('changed native tail lane permutation')
        self.steps.append(pc)
        self.add('byte permutation instruction PC',self.word('pc'),pc)
        source=self.word(f'q{v}')
        indices=[0,0,1,1,2,2,3,3] if zipped else [0,2,4,6,0,2,4,6]
        low=self.a.concat([self.a.extract(8*j+7,8*j,source) for j in reversed(indices)])
        self.reg(getattr(self.r,f'q{v}'),self.a.zx(64,low))
        self.start(pc+4)
        return inst

    def access(self,m,write):
        # Check every actual load and store against the dynamically located
        # tail. The full-block prefix and the rest of the allocation are out
        # of bounds for these wrapper instructions.
        r=self.locate(m.getAddress(),m.getSize())
        if r and r.name=='private_destination':
            j=m.getAddress()-self.tail.evaluate()
            if not 0 <= j or j+m.getSize()>self.count:
                raise ValueError('payload wrapper accessed outside exact tail')
            self.add('payload tail address',m.getLeaAst(),self.tail+self.bv(j))
        else:
            super().access(m,write)


def tail(image,r):
    s=Payload(image,stack_bytes=320,sp_offset=320)
    n=s.length(10,61450,128+r)
    s.domain.append(s.a.equal(n&s.bv(63),s.bv(r)))
    q=s.a.bvlshr(n,s.bv(6))
    core=s.place('original_stream_state',129,True)
    dst=s.place('private_destination',61450,True)
    s.tail=dst+n-s.bv(r)
    s.count=r
    message=s.arbitrary('original_tail_',r)
    pads=s.arbitrary('scalar_keystream_',64)
    key=s.arbitrary('receive_key_',32)
    initial=list(b'expand 32-byte k')+key+[1]+[0]*15
    s.write(core,initial)
    s.write(core+s.bv(128),[0])
    s.write(s.tail,message)
    s.put(x0=core,x1=dst,x2=n,x30=RETURN)
    bank={f'x{i}':s.word(f'x{i}') for i in range(19,30)}
    s.start(STREAM)
    s.until(BULK)
    desc=s.word('sp')+s.bv(8)
    s.args('bulk core and descriptor',core,desc)
    s.bytes_at('bulk in-place source destination and quotient',desc,bytes_le(s,dst,8)*2+bytes_le(s,q,8))
    s.add('bulk call return',s.word('x30'),0x517510)
    s.bytes_at('bulk initial key/counter/nonce',core,initial)
    # For q>0 the position-independent HOL bulk theorem owns exactly 64*q
    # destination bytes, advances the counter q times, and preserves the ABI.
    # For q=0 zero_bulk() independently executes the original empty branch.
    s.ordinary('linked in-place bulk blocks',0x517510)
    ctr=s.bv(1)+q
    s.write(core+s.bv(48),bytes_le(s,ctr,4))
    if r:
        s.until(SCALAR)
        s.args('one remainder block in local cache',core,core+s.bv(64))
        s.bytes_at('tail block key/counter/nonce',core,initial[:48]+bytes_le(s,ctr,4)+[0]*12)
        s.ordinary('linked scalar ChaCha block',0x517524)
        s.write(core+s.bv(64),pads)
        s.write(core+s.bv(48),bytes_le(s,ctr+s.bv(1),4))
    s.until(RETURN)
    s.bytes_at('each emitted tail byte equals ciphertext XOR scalar keystream',s.tail,[b^k for b,k in zip(message,pads[:r],strict=True)])
    s.bytes_at('returned cursor is length modulo 64',core+s.bv(128),[r])
    s.add('caller stack restored',s.word('sp'),s.sp)
    for reg,v in bank.items():s.add('stream caller '+reg,s.word(reg),v)
    return s.result()


def zero_bulk(image):
    s=Transport(image,stack_bytes=192,sp_offset=192)
    core=s.place('original_stream_state',129,True)
    dst=s.place('private_destination',61450,True)
    desc=s.place('in_place_descriptor',24)
    state=s.arbitrary('empty_bulk_state_',64)
    s.write(core,state)
    s.words(desc,dst,dst,0)
    s.put(x0=core,x1=desc,x30=0x517510)
    bank={f'x{i}':s.word(f'x{i}') for i in range(19,30)}
    s.start(BULK)
    s.until(0x517510)
    s.bytes_at('zero-block call preserves original state',core,state)
    s.add('zero-block SP preserved',s.word('sp'),s.sp)
    for reg,v in bank.items():s.add('zero-block '+reg,s.word(reg),v)
    return s.result()
