//! The one-use stock sender and its fresh-key tests share one operand selection.
use vstd::prelude::*;
use confined_boundary::{composition::clear,noise_nk::{Channel,Primitives}};
#[cfg(verus_keep_ghost)]
use confined_boundary::composition::Transport;
use crate::{padded as p,traffic as t,blocks,Direction,admitted,stock};

verus! {
pub struct Send { real:Vec<u8>, alternate:Vec<u8>, use_original:bool }
impl Send {
    pub closed spec fn original(&self)->Seq<u8> {self.real@}
    pub closed spec fn alternate(&self)->Seq<u8> {self.alternate@}
    pub closed spec fn known(&self)->bool {self.use_original}
    pub open spec fn operand(&self,bit:bool)->Seq<u8> {
        if bit || self.known(){self.original()}else{self.alternate()}
    }
    pub open spec fn valid(&self)->bool {
        self.original().len()==self.alternate().len() && self.original().len()<=61454
    }
    pub open spec fn query(&self,bit:bool)->crate::observer::Query {
        crate::observer::Query{nonce:0,ad:Seq::empty(),plaintext:self.operand(bit)}
    }
}
pub fn prepare(d:Direction,cap:u32,record:&[u8],use_original:bool)->(s:Send)
    requires stock::supported(d,cap),admitted(d,cap,stock::zero_id(),record@),
    ensures s.valid(),s.known()==use_original,s.alternate()==stock::public_operand(d,cap),
        crate::codec::formatted(s.original(),record@,cap,crate::response(d)),
{
    let (original,alternate)=p::submit(d,cap,record);
    Send{real:original,alternate,use_original}
}

pub fn send<P:Primitives>(mut s:Send,bit:bool,ch:&mut Channel<P>,out:&mut[u8])->(ok:bool)
    requires s.valid(),old(out).len()==s.original().len()+16,
    ensures ok ==> final(out)@==P::seal_model(old(ch).send_key(),0,Seq::empty(),s.operand(bit)),
        !ok ==> forall|i:int|0<=i<final(out).len() ==> final(out)@[i]==0,
{
    let result=if bit || s.use_original{ch.seal_once(&s.real,out)}else{ch.seal_once(&s.alternate,out)};
    let ghost operand=s.operand(bit);
    clear(&mut s.real);clear(&mut s.alternate);
    let Ok(n)=result else{clear(out);return false;};
    if n!=out.len(){clear(out);return false;}
    proof {
        assert(out@.take(n as int) =~= out@);
        old(ch).packet_operations(out@,operand);
    }
    true
}

pub type Row<T>=(T,Option<Send>);
pub open spec fn ask<T>(bit:bool)->t::Ask<Row<T>> {
    |row:Row<T>|match row.1 {Some(s)=>Some(s.query(bit)),None=>None}
}
pub open spec fn test<T>(view:spec_fn(T,Option<Seq<u8>>)->bool)->t::Test<Row<T>> {
    p::observer(|row:Row<T>,reply:Option<t::Reply>|p::frame_observer(view)(row.0,reply))
}
pub proof fn selected<T>(rows:t::Local<Row<T>>,keys:t::Local<blocks::Table>,view:spec_fn(T,Option<Seq<u8>>)->bool)
    requires forall|i:int|0<=i<rows.len() ==> match #[trigger] rows[i].0.1 {Some(s)=>s.valid(),None=>true},
    ensures ({
        let h=492544nat;let l=ask::<T>(true);let r=ask::<T>(false);let f=test(view);
        let a=t::real(rows,keys,l,f,h,false);let b=t::real(rows,keys,r,f,h,false);
        let ai=t::ideal(rows,keys,l,f,h,false);let bi=t::ideal(rows,keys,r,f,h,false);
        &&& ai==bi && t::dist(a,b)<=t::dist(a,ai)+t::dist(b,bi)
    })
{
    let h=492544nat;let l=ask::<T>(true);let r=ask::<T>(false);
    assert forall|i:int|0<=i<rows.len() implies p::compatible(l(#[trigger] rows[i].0),r(rows[i].0)) by {
        assert(match rows[i].0.1 {Some(s)=>s.valid(),None=>true});
    }
    assert forall|bit:bool,i:int|0<=i<rows.len() && rows[i].1>0 implies
        match #[trigger] ask::<T>(bit)(rows[i].0) {None=>true,Some(q)=>t::width(q)<=h
            && q.plaintext.len()<=blocks::provider_max() && q.nonce<crate::primitive::nonces()} by {
        if let Some(s)=rows[i].0.1 {assert(s.valid());assert(s.operand(bit).len()<=61454);}
    }
    assert(t::within(rows,l,h));assert(t::within(rows,r,h));
    p::guarded_gap(rows,keys,l,r,|row:Row<T>,reply:Option<t::Reply>|p::frame_observer(view)(row.0,reply),h);
}

pub proof fn ciphertext(s:&Send,bit:bool,b:blocks::Table,key:Seq<u8>)
    requires s.valid(),forall|c:u32| (#[trigger] b(0,c))@==blocks::real_block(key,0,c),
    ensures ({
        let q=s.query(bit);
        p::frame(t::from_bits(t::tape(b,q),q,false))==
            confined_boundary::packet_game::packet_frame(crate::wire_source::seal(key,s.operand(bit)))
    }),
{
    let q=s.query(bit);
    t::sender_wire(b,key,q,false);
    assert(Seq::new(q.plaintext.len(),|i:int|t::padded(q.plaintext,i,false)) =~= q.plaintext);
}
}
