// Privacy of the actual stock alternate and a private record at the same public cap.
use vstd::prelude::*;
use crate::{observer::Query,traffic as t,blocks,stock,Direction,admitted};
use t::{Bits,Reply,Local,Ask,Test};

verus! {
pub fn submit(direction:Direction,cap:u32,record:&[u8])->(pair:(Vec<u8>,Vec<u8>))
    requires stock::supported(direction,cap),admitted(direction,cap,stock::zero_id(),record@),
    ensures pair.0@.len()==pair.1@.len(),
        pair.1@==stock::public_operand(direction,cap),
        crate::codec::formatted(pair.0@,record@,cap,crate::response(direction)),
        pair.0.len()==cap+if crate::response(direction){14int}else{13int},
{stock::submit(direction,cap,record)}

// The observer receives the common prior and the reply, never the query object
// (which would disclose which of the two private operands was submitted).
pub type PublicTest<T> = spec_fn(T,Option<Reply>)->bool;
pub open spec fn observer<T>(v:PublicTest<T>)->Test<T> {
    |x:T,r:Option<(Query,Reply)>|v(x,match r {Some((_,c))=>Some(c),None=>None})
}
pub open spec fn compatible(left:Option<Query>,right:Option<Query>)->bool {
    match (left,right) {
        (None,None)=>true,
        (Some(a),Some(b))=>a.nonce==b.nonce && a.ad==b.ad && a.plaintext.len()==b.plaintext.len(),
        _=>false,
    }
}
proof fn zero_reply(a:Query,b:Query,tape:Bits)
    requires compatible(Some(a),Some(b)),
    ensures t::from_bits(tape,a,true)==t::from_bits(tape,b,true),
{
    assert(t::from_bits(tape,a,true).0 =~= t::from_bits(tape,b,true).0);
}
proof fn zero_votes<T>(x:T,left:Ask<T>,right:Ask<T>,v:PublicTest<T>,h:nat)
    requires compatible(left(x),right(x)),
    ensures t::ideal_vote(x,left,observer(v),h,true)==t::ideal_vote(x,right,observer(v),h,true),
{
    if let Some(a)=left(x) {
        let b=right(x).unwrap();
        assert forall|s:Bits| t::from_bits(s,a,true)==#[trigger] t::from_bits(s,b,true) by {zero_reply(a,b,s);}
        let f=observer(v);
        assert((|s:Bits|t::vote(f(x,Some((a,t::from_bits(s,a,true)))))) =~=
               (|s:Bits|t::vote(f(x,Some((b,t::from_bits(s,b,true)))))));
    }
}
proof fn zero_sum<T>(d:Local<T>,left:Ask<T>,right:Ask<T>,v:PublicTest<T>,h:nat)
    requires forall|i:int|0<=i<d.len() ==> compatible(left(#[trigger] d[i].0),right(d[i].0)),
    ensures t::sum(d,|x:T|t::ideal_vote(x,left,observer(v),h,true))==
            t::sum(d,|x:T|t::ideal_vote(x,right,observer(v),h,true)),
    decreases d.len(),
{
    if d.len()>0 {
        let p=d.drop_last();
        assert forall|i:int|0<=i<p.len() implies compatible(left(#[trigger] p[i].0),right(p[i].0)) by {assert(p[i]==d[i]);}
        zero_sum(p,left,right,v,h);
        assert(d.last()==d[d.len()-1]);zero_votes(d.last().0,left,right,v,h);
    }
}

// Counts have the parent's common denominator mass(d) * mass(keys) * 2^h.
pub proof fn guarded_gap<T>(d:Local<T>,keys:Local<blocks::Table>,left:Ask<T>,right:Ask<T>,v:PublicTest<T>,h:nat)
    requires t::within(d,left,h),t::within(d,right,h),
        forall|i:int|0<=i<d.len() ==> compatible(left(#[trigger] d[i].0),right(d[i].0)),
    ensures ({
        let f=observer(v);
        let a=t::real(d,keys,left,f,h,false);let b=t::real(d,keys,right,f,h,false);
        let ai=t::ideal(d,keys,left,f,h,false);let bi=t::ideal(d,keys,right,f,h,false);
        &&& ai==bi
        &&& t::dist(a,b)<=t::dist(a,ai)+t::dist(b,bi)
    }),
{
    let f=observer(v);
    t::identical(d,left,f,h);
    t::identical(d,right,f,h);
    zero_sum(d,left,right,v,h);
}

pub struct Operands { left:Vec<u8>, right:Vec<u8> }
impl Operands {
    pub closed spec fn real(&self)->Seq<u8> {self.left@}
    pub closed spec fn dummy(&self)->Seq<u8> {self.right@}
    pub open spec fn valid(&self)->bool {self.real().len()==self.dummy().len() && self.real().len()<=61454}
    pub open spec fn query(&self,alternate:bool)->Query {
        Query{nonce:0,ad:Seq::empty(),plaintext:if alternate{self.dummy()}else{self.real()}}
    }
}
pub fn prepare(d:Direction,cap:u32,record:&[u8])->(out:Operands)
    requires stock::supported(d,cap),admitted(d,cap,stock::zero_id(),record@),
    ensures out.valid(),out.dummy()==stock::public_operand(d,cap),
        crate::codec::formatted(out.real(),record@,cap,crate::response(d)),
{
    let (left,right)=submit(d,cap,record);
    Operands{left,right}
}

pub type Row<T>=(T,Option<Operands>);
pub open spec fn ask<T>(alt:bool)->Ask<Row<T>> {
    |r:Row<T>| match r.1 {Some(pair)=>Some(pair.query(alt)),None=>None}
}
pub open spec fn prior_test<T>(test:PublicTest<T>)->PublicTest<Row<T>> {
    |r:Row<T>,v:Option<Reply>|test(r.0,v)
}
pub proof fn stock_gap<T>(d:Local<Row<T>>,keys:Local<blocks::Table>,test:PublicTest<T>)
    requires forall|i:int|0<=i<d.len() ==> match #[trigger] d[i].0.1 {Some(p)=>p.valid(),None=>true},
    ensures ({
        let h=492544nat; let l=ask::<T>(false);let r=ask::<T>(true);let f=observer(prior_test(test));
        let a=t::real(d,keys,l,f,h,false);let b=t::real(d,keys,r,f,h,false);
        let ai=t::ideal(d,keys,l,f,h,false);let bi=t::ideal(d,keys,r,f,h,false);
        &&& ai==bi && t::dist(a,b)<=t::dist(a,ai)+t::dist(b,bi)
    }),
{
    let h=492544nat;let l=ask::<T>(false);let r=ask::<T>(true);
    assert forall|i:int|0<=i<d.len() implies compatible(l(#[trigger] d[i].0),r(d[i].0)) by {
        assert(match d[i].0.1 {Some(p)=>p.valid(),None=>true});
    }
    assert forall|alt:bool,i:int|0<=i<d.len() && d[i].1>0 implies
        match #[trigger] ask::<T>(alt)(d[i].0) {None=>true,Some(q)=>t::width(q)<=h
            && q.plaintext.len()<=blocks::provider_max() && q.nonce<crate::primitive::nonces()} by {
        if let Some(p)=d[i].0.1 {assert(p.valid());assert(p.query(alt).plaintext.len()<=61454);}
    }
    assert(t::within(d,l,h));assert(t::within(d,r,h));
    guarded_gap(d,keys,l,r,prior_test(test),h);
}

// Serialize exactly the body and the 16 little-endian tag octets of sender_wire.
pub open spec fn frame(r:Reply)->Seq<u8> {
    confined_boundary::packet_game::packet_frame(r.0+crate::wire_source::digits(r.1,16))
}
pub proof fn stock_sender_frame(pair:&Operands,alt:bool,b:blocks::Table,key:Seq<u8>)
    requires pair.valid(),
        forall|c:u32| (#[trigger] b(0,c))@==blocks::real_block(key,0,c),
    ensures ({
        let q=pair.query(alt);
        frame(t::from_bits(t::tape(b,q),q,false))==
            confined_boundary::packet_game::packet_frame(crate::wire_source::seal(key,q.plaintext))
    }),
{
    let q=pair.query(alt);
    t::sender_wire(b,key,q,false);
    assert(Seq::new(q.plaintext.len(),|i:int|t::padded(q.plaintext,i,false)) =~= q.plaintext);
}

// A public test may process this frame incrementally and stop on observed bytes.
pub open spec fn frame_observer<T>(view:spec_fn(T,Option<Seq<u8>>)->bool)->PublicTest<T> {
    |x:T,r:Option<Reply>|view(x,match r {Some(v)=>Some(frame(v)),None=>None})
}
pub proof fn stock_frame_gap<T>(d:Local<Row<T>>,keys:Local<blocks::Table>,view:spec_fn(T,Option<Seq<u8>>)->bool)
    requires forall|i:int|0<=i<d.len() ==> match #[trigger] d[i].0.1 {Some(p)=>p.valid(),None=>true},
    ensures ({
        let h=492544nat;let l=ask::<T>(false);let r=ask::<T>(true);let f=observer(prior_test(frame_observer(view)));
        let a=t::real(d,keys,l,f,h,false);let b=t::real(d,keys,r,f,h,false);
        let ai=t::ideal(d,keys,l,f,h,false);let bi=t::ideal(d,keys,r,f,h,false);
        &&& ai==bi && t::dist(a,b)<=t::dist(a,ai)+t::dist(b,bi)
    }),
{stock_gap(d,keys,frame_observer(view));}
}
