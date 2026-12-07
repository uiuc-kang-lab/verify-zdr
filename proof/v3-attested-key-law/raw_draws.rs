//! Real key generation at its three source coordinates, with caller multiplicity and ideal padding.
use vstd::prelude::*;
use crate::{finite as f,noise,probability::Population,experiment::{Point,Group},second_mix as mix,
    tickets as raw,sampled as src,key_law as law,key_law::tickets as bank,split_law as s};
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse;
verus! {
pub struct Secrets {pub initiator:Seq<u8>,pub responder_static:Seq<u8>,pub responder_ephemeral:Seq<u8>}
pub type Pads=(nat,nat,nat);
pub open spec fn valid(x:Secrets)->bool {x.initiator.len()==32 && x.responder_static.len()==32 && x.responder_ephemeral.len()==32}
pub open spec fn pad_ok(x:Pads)->bool {x.0<s::width() && x.1<s::width() && x.2<s::width()}
pub open spec fn pack(p:Population,c:nat,x:Secrets,k:Pads)->nat {
    let w=s::width();let i=c*w+f::rank(x.responder_ephemeral);
    let u=f::rank(x.responder_static)*w+f::rank(x.initiator);
    (((i*(p.samples*p.samples)+u)*w+k.0)*w+k.1)*w+k.2
}
proof fn digit(i:nat,r:nat,w:nat,n:nat)
    requires r<w,i<n,
    ensures (i*w+r)/w==i && (i*w+r)%w==r && i*w+r<n*w,
{
    lemma_fundamental_div_mod_converse((i*w+r) as int,w as int,i as int,r as int);
    assert(i*w+r<n*w) by(nonlinear_arith) requires i<n,r<w;
}
pub proof fn from_source(p:Population,g:Group,c:nat,x:Secrets,k:Pads)
    requires c<p.contexts,valid(x),pad_ok(k),
    ensures ({
        let q=raw::with_contexts(p,g);let r=pack(q,c,x,k);let (j,u,a,b,d)=bank::unpack(q,r);
        &&& r<bank::size(q) && bank::weight(q,r)==(p.weight)(c) && (a,b,d)==k
        &&& j==c*q.samples+f::rank(x.responder_ephemeral)
        &&& u==f::rank(x.responder_static)*q.samples+f::rank(x.initiator)
        &&& j/q.samples==c && j%q.samples==f::rank(x.responder_ephemeral)
        &&& u/q.samples==f::rank(x.responder_static) && u%q.samples==f::rank(x.initiator)
        &&& raw::word(j%q.samples)==x.responder_ephemeral && raw::word(u%q.samples)==x.initiator
        &&& raw::word(u/q.samples)==x.responder_static
    }),
{
    f::byte_roundtrip(x.initiator);f::byte_roundtrip(x.responder_static);f::byte_roundtrip(x.responder_ephemeral);
    let a=f::rank(x.initiator);let b=f::rank(x.responder_static);let e=f::rank(x.responder_ephemeral);
    raw::three(p,g,c,a,b,e);let w=s::width();let q=raw::with_contexts(p,g);
    let u=b*w+a;let j=c*w+e;let n=q.samples*q.samples;
    digit(j,u,n,q.contexts);let row=j*n+u;digit(row,k.0,w,q.contexts*n);
    digit(row*w+k.0,k.1,w,q.contexts*n*w);digit((row*w+k.0)*w+k.1,k.2,w,q.contexts*n*w*w);
}
/// Use the same checked NSM fill as the adapter. The raw ticket begins at the
/// old supplied length; any device overshoot remains outside this ticket.
pub fn device<S:confined_boundary::entropy::Source>(source:&mut S,failed:&mut bool,out:&mut [u8;32])->(ok:bool)
    ensures *final(failed)==(*old(failed)||!ok),
        !ok ==> forall|i:int|0<=i<32 ==> #[trigger] final(out)@[i]==0,
        ok ==> ({
            let start=old(source).supplied().len() as int;let bytes=final(source).supplied();
            let actual=bytes.subrange(start,start+32);let id=f::rank(actual);
            &&& bytes.len()>=start+32 && final(out)@==actual
            &&& id<raw::width() && raw::word(id)==actual
            &&& confined_boundary::public_key_sampling::encode(raw::exponent(id))==confined_boundary::noise_encoding::clamp_model(actual)
        }),
{
    let ok=confined_boundary::entropy::fill(source,failed,&mut out[..]);
    if ok {proof {f::byte_roundtrip(out@);raw::forward(f::rank(out@));}}
    ok
}
pub proof fn source_job<P:noise::Primitives,S>(p:Population,public:raw::Public,shared:raw::Shared,eq:spec_fn(Point,Point)->bool,
    plans:law::Plans<S>,xs:spec_fn(nat)->src::Context,c:nat,x:Secrets,k:Pads,w:src::Writes)
    requires c<p.contexts,valid(x),pad_ok(k),p.h==mix::mac::<P>(),
        src::matches::<P>(public,shared,x.initiator,x.responder_static,x.responder_ephemeral),
        src::written::<P>(xs(c),src::pubkey(public,x.initiator),src::pubkey(public,x.responder_static),
            x.initiator,x.responder_ephemeral,w),
        forall|j:nat| #[trigger] plans(j).caller==src::caller(xs,j),
    ensures ({
        let q=raw::with_contexts(p,raw::group(public,shared,eq));let r=pack(q,c,x,k);
        let (j,u,_,_,_)=bank::unpack(q,r);let names=q.setup(u).public().names;
        let outcome=bank::run::<P,S>(q,plans,r,true);
        &&& r<bank::size(q) && bank::weight(q,r)==(p.weight)(c)
        &&& names==(src::pubkey(public,x.initiator),src::pubkey(public,x.responder_static))
        &&& outcome==law::deliver(plans(j),names,w.first,w.second,w.ck2)
        &&& outcome.key.is_some() ==> outcome.key==Some(w.ck2)
    }),
{
    let g=raw::group(public,shared,eq);let q=raw::with_contexts(p,g);
    from_source(p,g,c,x,k);let r=pack(q,c,x,k);let (j,u,_,_,_)=bank::unpack(q,r);
    f::byte_roundtrip(x.initiator);f::byte_roundtrip(x.responder_static);f::byte_roundtrip(x.responder_ephemeral);
    let a=f::rank(x.initiator);let b=f::rank(x.responder_static);let e=f::rank(x.responder_ephemeral);
    raw::three(p,g,c,a,b,e);let n=q.samples*q.samples;let w0=q.samples;
    let j0=c*w0+e;let u0=b*w0+a;digit(j0,u0,n,q.contexts);
    assert(j==j0 && u==u0);
    src::reached::<P>(p,public,shared,eq,xs,c,x.initiator,x.responder_static,x.responder_ephemeral,w);
    assert(plans(j).caller==src::caller(xs,j));
}
}
