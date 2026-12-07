//! Public response-size representatives for a nominated three-byte header read.
use confined_boundary::offer;
use owned_application::causal_sizing::{decide, Decision, PublicSizing};
use vstd::prelude::*;

verus! {

pub open spec fn maximum(upper:u32,cap:u32)->u32 {
    if 144*upper < cap { (144*upper) as u32 } else { cap }
}
pub open spec fn bucket(body:u32)->u32 { ((body as int+26)/256) as u32 }
pub open spec fn bands(upper:u32,cap:u32)->u32 { (1+bucket(maximum(upper,cap))) as u32 }
pub open spec fn representative(slot:u32)->u32 {
    if slot==0 {0} else {(256*slot-26) as u32}
}
pub open spec fn prefix(body:u32)->Seq<u8> { offer::word_bytes((body+26) as u32).take(3) }

pub proof fn band_limits(upper:u32,cap:u32)
    requires upper<=256,cap<=61440,
    ensures maximum(upper,cap)<=cap, maximum(upper,cap)<=144*upper,
        bands(upper,cap)==1+(maximum(upper,cap) as int+26)/256,
        1<=bands(upper,cap)<=145, upper<=1 ==> bands(upper,cap)==1,
{}

pub fn count(upper:u32,cap:u32)->(n:u32)
    requires upper<=256,cap<=61440,
    ensures n==bands(upper,cap),1<=n<=145,
{
    let by_tokens=144*upper;
    let max=if by_tokens<cap {by_tokens} else {cap};
    proof {band_limits(upper,cap);}
    1+(max+26)/256
}

pub proof fn fits(upper:u32,cap:u32,slot:u32)
    requires upper<=256,cap<=61440,slot<bands(upper,cap),
    ensures representative(slot)<=maximum(upper,cap)<=cap,
        bucket(representative(slot))==slot,
{
    band_limits(upper,cap);
}

struct Offered { body:u32 }

impl PublicSizing for Offered {
    type Past=u32;
    closed spec fn past(&self)->u32 {self.body}
    open spec fn rule()->spec_fn(u32,usize)->Option<u32> { |body,_|Some(body) }
    fn choose(&self,_socket:usize)->Option<u32> {Some(self.body)}
}

/// Only public caps, the socket, and the previously chosen slot enter the decision.
pub fn choose(socket:usize,upper:u32,cap:u32,slot:u32)->(out:Decision)
    requires upper<=256,cap<=61440,slot<bands(upper,cap),
    ensures out.socket()==socket, out.body()==Some(representative(slot)),
        representative(slot)<=maximum(upper,cap)<=cap, bucket(representative(slot))==slot,
{
    proof {band_limits(upper,cap); fits(upper,cap,slot);}
    let body=if slot==0 {0} else {256*slot-26};
    decide(&Offered{body},socket)
}

proof fn word_prefix(body:u32)
    requires body<=61440,
    ensures prefix(body)==seq![0u8,0u8,bucket(body) as u8], bucket(body)<=240,
{
    let k=(body+26) as u32;
    assert((k>>24) as u8==0 && (k>>16) as u8==0 && k>>8==k/256u32)
        by(bit_vector) requires k<=61466u32;
    assert(prefix(body) =~= seq![0u8,0u8,bucket(body) as u8]);
}

/// The third octet selects exactly one fitting representative for this body.
pub proof fn exact_slot(upper:u32,cap:u32,body:u32,slot:u32)
    requires upper<=256,cap<=61440,body<=maximum(upper,cap),slot<bands(upper,cap),
    ensures bucket(body)<bands(upper,cap),
        (prefix(body)==prefix(representative(slot)))==(slot==bucket(body)),
        representative(slot)<=cap,
{
    band_limits(upper,cap); fits(upper,cap,slot);
    word_prefix(body);word_prefix(representative(slot));
    if slot!=bucket(body) {assert(prefix(body)[2]!=prefix(representative(slot))[2]);}
}

pub open spec fn matching(body:u32,n:nat)->nat decreases n {
    if n==0 {0} else {
        let j=(n-1) as nat;
        matching(body,j) + if prefix(body)==prefix(representative(j as u32)) {1nat} else {0nat}
    }
}

proof fn counted_prefix(upper:u32,cap:u32,body:u32,n:nat)
    requires upper<=256,cap<=61440,body<=maximum(upper,cap),n<=bands(upper,cap),
    ensures matching(body,n)==(if bucket(body)<n {1nat}else{0nat}),
    decreases n,
{
    if n>0 {
        let j=(n-1) as nat;
        counted_prefix(upper,cap,body,j);
        exact_slot(upper,cap,body,j as u32);
    }
}

/// Counting measure gives each slot one ticket. Conditional on any true body,
/// an independent uniform draw therefore has one matching ticket in bands slots.
pub proof fn uniform_slots(upper:u32,cap:u32,body:u32)
    requires upper<=256,cap<=61440,body<=maximum(upper,cap),
    ensures 1<=bands(upper,cap)<=145,
        matching(body,bands(upper,cap) as nat)==1,
        prefix(body)==prefix(representative(bucket(body))),
        upper<=1 ==> bands(upper,cap)==1 && prefix(body)==prefix(0),
{
    band_limits(upper,cap);
    exact_slot(upper,cap,body,0);
    exact_slot(upper,cap,body,bucket(body));
    counted_prefix(upper,cap,body,bands(upper,cap) as nat);
}
}
