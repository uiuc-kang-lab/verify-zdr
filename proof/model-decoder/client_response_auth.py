"""The selected client's complete empty-AD Poly1305 block schedule."""
from client_response_open import COMPARE, Transport

ENTRY, LOOP, TAIL, PROC, FINALIZE = 0x516e60,0x516e78,0x516e90,0x517b3c,0x517b04


def initial(image,witness):
    s=Transport(image,stack_bytes=256,sp_offset=144)
    n=s.symbol('arbitrary_ciphertext_length',witness)
    s.domain.extend([s.a.bvuge(n,s.bv(10)),s.a.bvule(n,s.bv(61450))])
    ctx=s.place('poly1305_object',185,True)
    data=s.place('private_destination',61450,True)
    s.write_windows=[(ctx+s.bv(36),20),(s.sp-s.bv(80),160)]
    s.write(ctx,s.arbitrary('arbitrary_poly_state_',56))
    s.put(x19=ctx,x20=n,x21=data,x23=0,x29=s.sp+s.bv(80))
    s.mac_saved={k:s.word(k) for k in ('sp','x19','x20','x21','x22','x23','x29')}
    return s,n,ctx,data


def entry(image,bulk):
    s,n,ctx,data=initial(image,33 if bulk else 12)
    cond=s.a.bvuge(n,s.bv(16))
    s.domain.append(cond if bulk else s.a.lnot(cond))
    s.start(ENTRY)
    s.until(LOOP,TAIL)
    s.add('main loop iff at least one ciphertext block',s.word('pc'),LOOP if bulk else TAIL)
    masked=n & s.bv(0xfffffffffffffff0)
    s.add('tail count is length modulo 16',s.word('x25'),n&s.bv(15))
    s.add('full ciphertext block span',s.word('x24'),masked)
    if bulk:
        s.add('first full block at original ciphertext copy',s.word('x1'),data)
        s.add('initial positive countdown',s.word('x26'),masked)
    for reg,v in s.mac_saved.items():s.add('MAC owner '+reg,s.word(reg),v)
    return s.result()


def block(image,last):
    s,n,ctx,data=initial(image,61)
    i=s.symbol('already_processed_full_blocks',2 if last else 1)
    blocks=s.a.bvlshr(n,s.bv(4))
    s.domain.append(s.a.bvult(i,blocks))
    next_i=i+s.bv(1)
    final=s.a.equal(next_i,blocks)
    s.domain.append(final if last else s.a.lnot(final))
    next_addr=data+(i<<s.bv(4))
    s.variable_reads=[(next_addr,16)]
    s.write(next_addr,s.arbitrary('next_arbitrary_ciphertext_block_',16))
    remaining=(blocks-i)<<s.bv(4)
    s.put(x1=next_addr,x26=remaining,x24=n & s.bv(0xfffffffffffffff0),x25=n & s.bv(15))
    s.start(LOOP)
    s.until(PROC)
    s.args('Poly update on exactly block i',ctx,next_addr)
    s.add('next cursor saved while computing block',s.word('x27'),next_addr+s.bv(16))
    s.until(LOOP,TAIL)
    s.add('exit only after last full block',s.word('pc'),TAIL if last else LOOP)
    s.add('next full block address',s.word('x1'),data+(next_i<<s.bv(4)))
    s.add('strictly decreased block countdown',s.word('x26'),remaining-s.bv(16))
    s.add('tail length survives bulk',s.word('x25'),n & s.bv(15))
    s.add('aligned span survives bulk',s.word('x24'),n & s.bv(0xfffffffffffffff0))
    s.add('same accumulator',s.word('x19'),ctx)
    s.add('same ciphertext length',s.word('x20'),n)
    for reg,v in s.mac_saved.items():s.add('MAC owner '+reg,s.word(reg),v)
    return s.result()


def tail(image,r):
    s,n,ctx,data=initial(image,32+r)
    rem=n&s.bv(15)
    s.domain.append(s.a.equal(rem,s.bv(r)))
    last=data+(n-rem)
    s.variable_reads=[(last,r)] if r else []
    suffix=s.arbitrary('ciphertext_tail_',r)
    s.write(last,suffix)
    s.put(x25=rem,x24=n-rem)
    s.start(TAIL)
    if r:
        s.until(PROC)
        s.args('padded ciphertext tail update',ctx,s.sp)
        s.bytes_at('tail then exactly enough zero fill',s.sp,suffix+[0]*(16-r))
        s.until(0x516ec8)
    s.until(PROC)
    s.args('final Poly1305 lengths block',ctx,s.sp)
    from client_application_verdict import bytes_le
    s.bytes_at('exact little-endian AD and ciphertext lengths',s.sp,[0]*8+bytes_le(s,n,8))
    s.until(0x516ed8)
    state=s.read(ctx,56)
    s.until(FINALIZE)
    s.args('finalize exact accumulated native state',s.sp)
    s.add('computed tag destination',s.word('x8'),s.sp+s.bv(64))
    s.bytes_at('full final state copied to finalizer',s.sp,state)
    s.until(0x517b44)
    s.bytes_at('actual arithmetic finalizer input',s.word('x0'),state)
    s.add('arithmetic leaf tag at comparison address',s.word('x8'),s.sp+s.bv(64))
    s.until(COMPARE)
    s.add('tag local still at comparison address',s.word('x29')-s.bv(16),s.sp+s.bv(64))
    for reg,v in s.mac_saved.items():s.add('MAC owner '+reg,s.word(reg),v)
    return s.result()
