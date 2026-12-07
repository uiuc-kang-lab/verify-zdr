use vstd::prelude::*;
use crate::{composition::Transport, duplex_response::compatible, handshake::Endpoint,
            noise_nk::{Channel, Primitives}};

verus! {

// RFC 8439, sections 2.1, 2.3, 2.5 and 2.8. Only the first transport
// nonce and empty associated data occur at this application boundary.
pub open spec fn le(data: Seq<u8>) -> nat decreases data.len() {
    if data.len() == 0 { 0 } else { data.first() as nat + 256 * le(data.skip(1)) }
}

pub open spec fn digits(x: nat, size: nat) -> Seq<u8> decreases size {
    if size == 0 { Seq::empty() }
    else { seq![(x % 256) as u8] + digits(x / 256, (size - 1) as nat) }
}

pub open spec fn rot(value: u32, bits: u32) -> u32 {
    (value << bits) | (value >> (32 - bits) as u32)
}

pub open spec fn quarter(s: Seq<u32>, i: int, j: int, k: int, l: int) -> Seq<u32> {
    let a = s[i].wrapping_add(s[j]);
    let d = rot(s[l] ^ a, 16);
    let c = s[k].wrapping_add(d);
    let b = rot(s[j] ^ c, 12);
    let a = a.wrapping_add(b);
    let d = rot(d ^ a, 8);
    let c = c.wrapping_add(d);
    let b = rot(b ^ c, 7);
    s.update(i,a).update(j,b).update(k,c).update(l,d)
}

pub open spec fn rounds(state: Seq<u32>, count: nat) -> Seq<u32> decreases count {
    if count == 0 { state } else {
        let s = quarter(state,0,4,8,12);
        let s = quarter(s,1,5,9,13);
        let s = quarter(s,2,6,10,14);
        let s = quarter(s,3,7,11,15);
        let s = quarter(s,0,5,10,15);
        let s = quarter(s,1,6,11,12);
        let s = quarter(s,2,7,8,13);
        rounds(quarter(s,3,4,9,14),(count - 1) as nat)
    }
}

pub open spec fn initial(key: Seq<u8>, counter: u32) -> Seq<u32> {
    let constants: Seq<u32> = seq![0x61707865,0x3320646e,0x79622d32,0x6b206574];
    constants + Seq::new(8,|i:int| le(key.subrange(4*i,4*i+4)) as u32)
        + seq![counter,0u32,0u32,0u32]
}

#[verifier::opaque]
pub closed spec fn block(key: Seq<u8>, counter: u32) -> Seq<u8> {
    let start = initial(key,counter);
    let final_state = rounds(start,10);
    Seq::new(64,|i:int| {
        let word = final_state[i/4].wrapping_add(start[i/4]);
        (word >> (8*(i%4)) as u32) as u8
    })
}

pub open spec fn stream(key: Seq<u8>, data: Seq<u8>) -> Seq<u8> {
    Seq::new(data.len(),|i:int| data[i] ^ block(key,(1+i/64) as u32)[i%64])
}

pub open spec fn field() -> nat { (4 * high_bit() - 5) as nat }
pub open spec fn high_bit() -> nat { 340282366920938463463374607431768211456nat }

pub open spec fn accumulator(r: nat, input: Seq<u8>, count: nat) -> nat decreases count {
    if count == 0 { 0 } else {
        let last = le(input.subrange(16*(count-1),16*(count as int)));
        ((accumulator(r,input,(count - 1) as nat) + last + high_bit()) * r) % field()
    }
}

pub open spec fn mac_input(data: Seq<u8>) -> Seq<u8> {
    data + Seq::new(((16-data.len()%16)%16) as nat,|_:int| 0u8)
         + Seq::new(8,|_:int| 0u8) + digits(data.len(),8)
}

#[verifier::opaque]
pub open spec fn tag(key: Seq<u8>, data: Seq<u8>) -> Seq<u8> {
    let first = block(key,0);
    let multiplier = (le(first.take(16)) as u128) & 0x0ffffffc0ffffffc0ffffffc0fffffffu128;
    let pad = le(first.subrange(16,32));
    let input = mac_input(data);
    digits(accumulator(multiplier as nat,input,input.len()/16) + pad,16)
}

pub open spec fn seal(key: Seq<u8>, plain: Seq<u8>) -> Seq<u8> {
    let encrypted = stream(key,plain);
    encrypted + tag(key,encrypted)
}

pub open spec fn open(key: Seq<u8>, cipher: Seq<u8>) -> Option<Seq<u8>> {
    let boundary = cipher.len() - 16;
    let encrypted = cipher.take(boundary);
    if cipher.len() >= 16 && cipher.skip(boundary) == tag(key,encrypted) {
        Some(stream(key,encrypted))
    } else { None }
}

pub proof fn size_of_digits(x: nat, size: nat)
    ensures digits(x,size).len() == size,
    decreases size,
{
    if size > 0 { size_of_digits(x/256,(size-1) as nat); }
}

proof fn tag_size(key: Seq<u8>, encrypted: Seq<u8>)
    ensures tag(key,encrypted).len() == 16,
{
    reveal(tag);
    let first = block(key,0);
    let multiplier = (le(first.take(16)) as u128) & 0x0ffffffc0ffffffc0ffffffc0fffffffu128;
    let input = mac_input(encrypted);
    size_of_digits(accumulator(multiplier as nat,input,input.len()/16) + le(first.subrange(16,32)),16);
}

pub proof fn first_packet(key: Seq<u8>, plain: Seq<u8>)
    ensures open(key,seal(key,plain)) == Some(plain),
            seal(key,plain).len() == plain.len() + 16,
{
    let encrypted = stream(key,plain);
    let authenticator = tag(key,encrypted);
    tag_size(key,encrypted);
    let wire = seal(key,plain);
    assert(wire.take(plain.len() as int) =~= encrypted);
    assert(wire.skip(plain.len() as int) =~= authenticator);
    assert forall|i:int| 0<=i<plain.len() implies #[trigger] stream(key,encrypted)[i] == plain[i] by {
        let p = plain[i];
        let mask = block(key,(1+i/64) as u32)[i%64];
        assert((p ^ mask) ^ mask == p) by(bit_vector);
    }
    assert(stream(key,encrypted) =~= plain);
}

pub open spec fn unchanged<T:Transport>(before:T, after:T) -> bool {
    forall|c:Seq<u8>| #[trigger] after.incoming(c)==before.incoming(c)
}

pub open spec fn admitted(role: Endpoint, n: nat) -> bool {
    if role == Endpoint::Client { 9 <= n <= 61449 } else { 10 <= n <= 61450 }
}

// The two interpretations are independently attributable: neither depends on
// the peer, the peer's plaintext, or an equality of two recorded ciphertexts.
pub open spec fn sending<P:Primitives>(s: Channel<P>) -> bool {
    forall|p:Seq<u8>| admitted(s.endpoint(),p.len()) ==>
        #[trigger] P::seal_model(s.send_key(),0,Seq::empty(),p) == seal(s.send_key(),p)
}

pub open spec fn receiving<P:Primitives>(r: Channel<P>, c: Seq<u8>) -> bool {
    P::open_model(r.receive_key(),0,Seq::empty(),c) == open(r.receive_key(),c)
}

pub proof fn same_key<S:Primitives,R:Primitives>(s: Channel<S>, r: Channel<R>, c: Seq<u8>)
    requires s.send_key().len()==32, s.send_key()==r.receive_key(), sending(s), receiving(r,c),
    ensures compatible(s,r,c),
{
    assert forall|p:Seq<u8>| #[trigger] s.outgoing(c,p) && admitted(s.endpoint(),p.len())
        implies r.incoming(c)==Some(p) by {
        s.packet_operations(c,p);
        r.packet_operations(c,p);
        first_packet(s.send_key(),p);
    }
}

// RFC 8439 section 2.1.1, plus the record MAC layout at an unaligned size.
spec fn round_input() -> Seq<u32> {
    seq![0x11111111u32,0x01020304,0x9b8d6f43,0x01234567]
}

spec fn mac_example() -> Seq<u8> { mac_input(seq![0u8,1,2,3,4,5,6,7,8]) }

pub proof fn numerical_examples() {
    assert(quarter(round_input(),0,1,2,3) =~= seq![0xea2a92f4u32,0xcb1cf8ce,0x4581472e,0x5881c4bb]) by(compute_only);
    assert(mac_example().len()==32 && mac_example()[9]==0 && mac_example()[16]==0 && mac_example()[24]==9) by(compute_only);
    assert(le(seq![0x78u8,0x56,0x34,0x12])==0x12345678nat) by(compute_only);
    assert(field()==1361129467683753853853498429727072845819nat) by(compute_only);
}
}
