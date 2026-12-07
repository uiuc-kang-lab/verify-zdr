//! Experimental, caller-buffered padded request/response traffic.
use confined_boundary::{noise_nk::{Channel,Primitives},composition::clear,records,offer};
#[cfg(verus_keep_ghost)]
use confined_boundary::{composition::Transport,freshness::Nonces,packet_game as packet};
#[path="../padded-record/codec.rs"] mod codec;
use vstd::prelude::*;

verus! {
pub enum Kind { Request, Response([u8;8]) }
pub open spec fn resp(k:Kind)->bool {k is Response}
pub open spec fn valid(k:Kind,cap:u32,m:Seq<u8>)->bool {
    1<=cap<=61440 && match k {
        Kind::Request=>records::request_valid(m,cap as usize),
        Kind::Response(id)=>records::response_valid(m,id@,cap as usize),
    }
}
pub open spec fn plain(k:Kind,cap:u32)->nat { (4+codec::overhead(resp(k))+cap) as nat }
pub open spec fn send_ready(k:Kind,cap:u32,m:Seq<u8>,scratch:nat,frame:nat)->bool {
    valid(k,cap,m) && scratch==plain(k,cap) && frame==4+plain(k,cap)+16
}
pub open spec fn open_ready(k:Kind,cap:u32,wire:Seq<u8>,scratch:nat,dest:nat)->bool {
    1<=cap<=61440 && scratch==plain(k,cap) && dest+4>=plain(k,cap) &&
        wire.len()==4+plain(k,cap)+16 && offer::word(wire,0)==plain(k,cap)+16
}
pub open spec fn zero(b:Seq<u8>)->bool {forall|i:int| 0<=i<b.len() ==> #[trigger] b[i]==0}
fn size(k:&Kind,cap:u32)->(n:Option<usize>)
    ensures n.is_some()==(1<=cap<=61440),n matches Some(v) ==> v==plain(*k,cap) && 13<v<=61454,
{
    if cap==0 || cap>61440 {return None;}
    Some(cap as usize+match k {Kind::Request=>13usize,Kind::Response(_)=>14usize})
}
fn accepts(k:&Kind,cap:u32,m:&[u8])->(ok:bool)
    requires 1<=cap<=61440, ensures ok==valid(*k,cap,m@),
{
    match k {Kind::Request=>records::validate_request(m,cap as usize),
        Kind::Response(id)=>records::validate_response(m,id,cap as usize).is_some()}
}

/// Encode directly into caller storage; no secondary plaintext allocation.
fn pack(k:&Kind,cap:u32,m:&[u8],b:&mut[u8])
    requires valid(*k,cap,m@),old(b).len()==plain(*k,cap),
    ensures codec::formatted(final(b)@,m@,cap,resp(*k)),
{
    clear(b);
    let n=m.len();
    b[2]=(n/256) as u8;b[3]=(n%256) as u8;
    b[4..4+n].copy_from_slice(m);
    proof {
        assert(b@.subrange(4,4+n as int) =~= m@);
        assert forall|j:int| 4+n<=j<b.len() implies #[trigger] b@[j]==0 by {}
    }
}

/// The channel records exactly the canonical padded operand. A successful
/// packet carries the authenticated header length and a nonce-zero seal.
pub fn send<P:Primitives>(ch:&mut Channel<P>,k:&Kind,cap:u32,record:&[u8],
    scratch:&mut[u8],wire:&mut[u8])->(ok:bool)
    ensures zero(final(scratch)@),!ok ==> zero(final(wire)@),
        final(ch).seal_calls()==old(ch).seal_calls()+(if send_ready(*k,cap,record@,old(scratch).len() as nat,old(wire).len() as nat){1nat}else{0nat}),
        final(ch).open_calls()==old(ch).open_calls(),
        final(ch).session()==old(ch).session() && final(ch).endpoint()==old(ch).endpoint() && final(ch).transcript()==old(ch).transcript(),
        final(ch).received()==old(ch).received(),
        ok ==> ({
            let m=final(ch).sent().last();
            let c=final(wire)@.skip(4);
            &&& valid(*k,cap,record@) && codec::formatted(m,record@,cap,resp(*k))
            &&& final(ch).sent()==old(ch).sent().push(m) && final(ch).send_used()
            &&& final(ch).seal_calls()==old(ch).seal_calls()+1
            &&& c.len()==plain(*k,cap)+16 && final(wire)@==packet::packet_frame(c)
            &&& c==P::seal_model(old(ch).send_key(),0,Seq::empty(),m)
        }),
{
    clear(scratch); clear(wire);
    let Some(n)=size(k,cap) else{return false;};
    if scratch.len()!=n || wire.len()!=4+n+16 || !accepts(k,cap,record) {return false;}
    pack(k,cap,record,scratch);
    let ghost m=scratch@;
    let encrypted=ch.seal_once(scratch,&mut wire[4..]);
    clear(scratch);
    let Ok(count)=encrypted else{clear(wire);return false;};
    if count!=n+16 {clear(wire);return false;}
    let ghost cipher=wire@.skip(4);
    proof {
        assert(encrypted is Ok && encrypted.unwrap()==n+16);
        assert(ch.sent()==old(ch).sent().push(m));
        assert(ch.sent().last()==m);
        assert(codec::formatted(m,record@,cap,resp(*k)));
        assert(cipher.take((n+16) as int) =~= cipher);
        assert(old(ch).outgoing(cipher,m));
        old(ch).packet_operations(cipher,m);
    }
    offer::write_word(wire,0,(n+16) as u32);
    proof {assert(wire@.skip(4) =~= cipher);assert(wire@ =~= packet::packet_frame(cipher));}
    true
}

/// Verify the complete canonical padded envelope in place and expose only
/// the original record after the appropriate boundary validator accepts it.
fn unpack(k:&Kind,cap:u32,b:&[u8],dest:&mut[u8])->(n:Option<usize>)
    requires 1<=cap<=61440,b.len()==plain(*k,cap),old(dest).len()+4>=b.len(),zero(old(dest)@),
    ensures forall|r:Seq<u8>| #[trigger] codec::formatted(b@,r,cap,resp(*k)) && valid(*k,cap,r) ==>
            n.is_some() && n.unwrap()==r.len() && final(dest)@.take(n.unwrap() as int)==r,
        match n {
        Some(l)=>l<=final(dest).len() && valid(*k,cap,final(dest)@.take(l as int)) &&
            codec::formatted(b@,final(dest)@.take(l as int),cap,resp(*k)) && zero(final(dest)@.skip(l as int)),
        None=>final(dest)@==old(dest)@,
    },
{
    let n=offer::read_word(b,0) as usize;
    proof {
        assert forall|r:Seq<u8>| #[trigger] codec::formatted(b@,r,cap,resp(*k)) implies
            n==r.len() && b@.subrange(4,4+n as int)==r by {}
    }
    if n>b.len()-4 {return None;}
    let r=&b[4..4+n];
    if !accepts(k,cap,r) {return None;}
    let mut i=4+n;
    while i<b.len()
        invariant 4+n<=i<=b.len(),n==offer::word(b@,0),forall|j:int| 4+n<=j<i ==> #[trigger] b@[j]==0,
        decreases b.len()-i,
    {if b[i]!=0 {
        proof {
            assert forall|r:Seq<u8>| ! #[trigger] codec::formatted(b@,r,cap,resp(*k)) by {
                if codec::formatted(b@,r,cap,resp(*k)) {assert(r.len()==n);assert(b@[i as int]==0);}
            }
        }
        return None;
    }i+=1;}
    proof {
        assert(b@[0]==0 && b@[1]==0);
        assert(codec::formatted(b@,r@,cap,resp(*k)));
    }
    dest[..n].copy_from_slice(r);
    proof {
        assert(dest@.take(n as int) =~= r@);
        assert forall|j:int| 0<=j<dest@.skip(n as int).len() implies #[trigger] dest@.skip(n as int)[j]==0 by {
            assert(old(dest)@[n+j]==0);
        }
    }
    Some(n)
}

pub fn open<P:Primitives>(ch:&mut Channel<P>,k:&Kind,cap:u32,wire:&[u8],scratch:&mut[u8],
    dest:&mut[u8])->(out:Option<usize>)
    ensures zero(final(scratch)@),out.is_none() ==> zero(final(dest)@),
        final(ch).open_calls()==old(ch).open_calls()+(if open_ready(*k,cap,wire@,old(scratch).len() as nat,old(dest).len() as nat){1nat}else{0nat}),
        final(ch).seal_calls()==old(ch).seal_calls(),
        final(ch).session()==old(ch).session() && final(ch).endpoint()==old(ch).endpoint() && final(ch).transcript()==old(ch).transcript(),
        final(ch).sent()==old(ch).sent(),
        forall|r:Seq<u8>| final(ch).received().len()>old(ch).received().len() &&
            #[trigger] codec::formatted(final(ch).received().last(),r,cap,resp(*k)) && valid(*k,cap,r)
                ==> out.is_some() && out.unwrap()==r.len() && final(dest)@.take(out.unwrap() as int)==r,
        out matches Some(n) ==> {
            let received=final(ch).received().last();let record=final(dest)@.take(n as int);
            &&& n<=final(dest).len() && valid(*k,cap,record) && zero(final(dest)@.skip(n as int))
            &&& codec::formatted(received,record,cap,resp(*k))
            &&& final(ch).received()==old(ch).received().push(received) && final(ch).receive_used()
            &&& final(ch).open_calls()==old(ch).open_calls()+1
            &&& wire@==packet::packet_frame(wire@.skip(4)) && wire.len()==4+plain(*k,cap)+16
            &&& P::open_model(old(ch).receive_key(),0,Seq::empty(),wire@.skip(4))==Some(received)
        },
{
    clear(scratch);clear(dest);
    let Some(n)=size(k,cap) else{return None;};
    if wire.len()!=4+n+16 || scratch.len()!=n || dest.len()<n-4 {return None;}
    if offer::read_word(wire,0) as usize!=n+16 {return None;}
    let cipher=&wire[4..];
    let decrypted=ch.open_once(cipher,scratch);
    let Ok(count)=decrypted else{clear(scratch);return None;};
    if count!=n {clear(scratch);return None;}
    let ghost received=scratch@;
    proof {
        assert(received.take(n as int) =~= received);
        old(ch).packet_operations(cipher@,received);
        assert(wire@.take(4) =~= wire@.subrange(0,4));
        assert(offer::word(wire@.take(4),0)==n+16);
        offer::canonical_word(wire@.take(4),(n+16) as u32);
        assert(wire@ =~= packet::packet_frame(cipher@));
    }
    let out=unpack(k,cap,scratch,dest);
    clear(scratch);
    out
}
}
