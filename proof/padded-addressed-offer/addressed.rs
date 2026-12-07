//! Project one selected context response and the original client's next read.
use vstd::prelude::*;
use confined_boundary::{effects::{self,Io,Error},offer,policy};
use issued_inputs::{Adapter,Event};
use issued_outputs::{self as out,issued_public,AnswerView,RawPort,ProtectedSink,Replies};
use query_driver::{Call,Input};
use wire_origin::{Payload,Relay};
use crate::{client,read,stopped as st};

verus! {
pub type Port<G,S> = Relay<Adapter<Replies<G,S>>>;
pub struct Seat {pub row:int,pub at:Call,pub previous:Option<usize>,pub nonce:[u8;32]}
pub open spec fn selected<G:RawPort,S:ProtectedSink>(r:&Port<G,S>,s:Seat)->bool {
    &&& r.valid() && 0<=s.row<r.log().len() && s.at.channel==Input::Context
    &&& r.log()[s.row].0==s.at && r.log()[s.row].1==Payload::Issue(s.previous,s.nonce)
}
pub open spec fn answer<G:RawPort,S:ProtectedSink>(r:&Port<G,S>,s:Seat)->AnswerView {
    out::view(r.log()[s.row].2)
}
pub open spec fn record<G:RawPort,S:ProtectedSink>(r:&Port<G,S>,s:Seat)->(Event,Option<out::Reply>) {
    r.oracle().lower().raw()[s.row]
}
pub open spec fn body<G:RawPort,S:ProtectedSink>(r:&Port<G,S>,s:Seat)->Option<Seq<u8>> {
    match issued_public::returned_frame(record(r,s).1){Some(f)=>Some(f.skip(4)),None=>None}
}
pub proof fn source<G:RawPort,S:ProtectedSink>(r:&Port<G,S>,s:Seat)
    requires selected(r,s),
    ensures ({
        let (e,raw)=record(r,s);let a=answer(r,s);
        &&& e.port==Input::Context && e.address==issued_inputs::replica(s.at)
        &&& e.value==issued_inputs::tuple(Payload::Issue(s.previous,s.nonce))
        &&& a==out::interpret(e,raw).0
        &&& a matches AnswerView::Ready(b) ==> offer::valid(b) && issued_public::returned_frame(raw)==Some(effects::frame(b))
        &&& a matches AnswerView::Ready(b) ==> match raw {
            Some(out::Reply::Context(issued_inputs::Cursor::NextResponder(j),out::Issued::Ready(echo,w))) =>
                j==s.at.context+1 && out::wraps(echo@,s.nonce@) && w@==effects::frame(b) && w@.skip(4)==b,
            _=>false,
        }
        &&& (a is Quiet || a is Refused) ==> issued_public::returned_frame(raw).is_none()
    }),
{
    issued_public::history(r);
    let (at,arg,val)=r.log()[s.row];
    let (e,raw)=r.oracle().lower().raw()[s.row];
    assert(out::view(val)==out::interpret(e,raw).0);
    match raw { Some(out::Reply::Context(_,out::Issued::Ready(_,w)))=>{}, _=>{} }
}

pub proof fn no_offer<G:RawPort,S:ProtectedSink,C>(r:&Port<G,S>,s:Seat,p:st::Policy<C>,key:[u8;32])
    requires selected(r,s),answer(r,s) is Quiet || answer(r,s) is Refused,
        (p.offer)(key)==body(r,s),
    ensures st::offered(p,key).offer.is_none(),!st::accept(p,key,st::offered(p,key)),
{
    source(r,s);
}

pub proof fn header(n:u32)
    ensures offer::word(offer::word_bytes(n),0)==n,
{
    assert(((n >> 24) as u8) as u32 * 16777216u32 + ((n >> 16) as u8) as u32 * 65536u32
        + ((n >> 8) as u8) as u32 * 256u32 + (n as u8) as u32==n) by(bit_vector);
}

pub proof fn decode<C>(p:st::Policy<C>,key:[u8;32],b:Seq<u8>,buf:Seq<u8>,z:Result<usize,Error>)
    requires offer::valid(b),buf.len()>=16560,(p.offer)(key)==Some(b),
        effects::frame_read(z,st::offered(p,key).offer.unwrap(),buf,16560),
    ensures ({
        let f=effects::frame(b);let k=read::cut(p.offer_read,f,f.len());let w=f.take(k as int);
        &&& st::offered(p,key).offer==Some(w) && k<=f.len()
        &&& z==(if k==f.len(){Ok(b.len() as usize)}else{Err(Error::Io)})
        &&& (k>=4 ==> buf.take(k as int-4)==b.take(k as int-4))
        &&& (k==0 ==> st::offered(p,key).offer==Some(Seq::<u8>::empty()))
    }),
{
    let f=effects::frame(b);let k=read::cut(p.offer_read,f,f.len());let w=f.take(k as int);
    read::bounded(p.offer_read,f,f.len());header(b.len() as u32);
    if k>=4 {
        assert(offer::word(w,0)==offer::word(offer::word_bytes(b.len() as u32),0));
        assert(w.skip(4) =~= b.take(k as int-4));
    }
    match z {
        Ok(n)=>{
            assert(w==st::offered(p,key).offer.unwrap());
            assert(w==effects::frame(buf.take(n as int)));
            assert(n<=buf.len());
            assert(offer::word_bytes(n as u32).len()==4);
            assert(buf.take(n as int).len()==n);
            assert(w.len()==k);
            assert(k==4+n);
            header(n as u32);
            assert(offer::word(w,0)==offer::word(offer::word_bytes(n as u32),0));
            assert(w.skip(4) =~= buf.take(n as int));
        },_=>{}
    }
    if k==0 {assert(w =~= Seq::<u8>::empty());}
}

pub enum Verdict<H:confined_boundary::handshake::Crypto>{
    Incomplete(Error),Refused,Approved(client::Accepted<H>),
}
pub fn receive<I:Io,P:client::Primitives,G:RawPort,S:ProtectedSink,C>(io:&mut I,primitives:&mut P,
    expected:policy::Policy,nonce:&[u8;32],offer_buffer:&mut[u8],first:&mut[u8;48],
    Ghost(relay):Ghost<&Port<G,S>>,Ghost(s):Ghost<Seat>,Ghost(p):Ghost<st::Policy<C>>,Ghost(key):Ghost<[u8;32]>)
    ->(v:Verdict<P::Handshake>)
    requires selected(relay,s),s.nonce==*nonce,old(offer_buffer).len()>=16560,
        answer(relay,s) matches AnswerView::Ready(b) && b.subrange(4,36)==key@,
        (p.offer)(key)==body(relay,s),
    ensures final(io).observed()==old(io).observed(),
        ({
            let b=(p.offer)(key).unwrap();let f=effects::frame(b);let h=st::offered(p,key);
            &&& issued_public::returned_frame(record(relay,s).1)==Some(f)
            &&& h.offer==Some(st::cut(f,p.offer_read))
            &&& final(io).received()==old(io).received()+h.offer.unwrap() ==> {
                &&& (v is Incomplete) == (h.offer!=Some(f))
                &&& v is Incomplete ==> v==Verdict::<P::Handshake>::Incomplete(Error::Io)
                &&& !(v is Incomplete) ==> final(offer_buffer)@.take(b.len() as int)==b
                &&& v matches Verdict::Approved(a) ==> client::accepted::<P>(expected,b,nonce,a,final(first)@)
                    && a.session().key==key
                &&& ((h.offer==Some(f) ==> (p.approve)(f)==(v is Approved))
                    ==> st::accept(p,key,h)==(v is Approved))
            }
        }),
{
    proof {source(relay,s);}
    let result=effects::read_frame(io,offer_buffer,176+16384);
    proof {
        let w=choose|w:Seq<u8>| io.received()==old(io).received()+w
            && #[trigger] effects::frame_read(result,w,offer_buffer@,16560);
        let h=st::offered(p,key);
        if io.received()==old(io).received()+h.offer.unwrap() {
            assert(w =~= io.received().skip(old(io).received().len() as int));
            assert(h.offer.unwrap() =~= io.received().skip(old(io).received().len() as int));
            let b=(p.offer)(key).unwrap();let f=effects::frame(b);
            decode(p,key,b,offer_buffer@,result);
            let k=read::cut(p.offer_read,f,f.len());
            if k==f.len(){assert(f.take(k as int) =~= f);assert(b.take(k as int-4) =~= b);}
        }
    }
    let length=match result{Ok(n)=>n,Err(e)=>return Verdict::Incomplete(e)};
    match client::approve(primitives,expected,nonce,&offer_buffer[..length],first) {
        Some(a)=>{
            proof {client::accepted_binding::<P>(expected,offer_buffer@.take(length as int),nonce,a,first@);}
            Verdict::Approved(a)
        },None=>Verdict::Refused,
    }
}
}
