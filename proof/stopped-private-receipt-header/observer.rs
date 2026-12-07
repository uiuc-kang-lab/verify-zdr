use vstd::prelude::*;
use joint_environment as joint;
use confined_boundary::{effects, forward_client as source, forwarded_receipt::Bytes,
    nitro_client::{Attested,Authority,Initiator}, noise_nk as nk, policy};
use crate::{cuts::{pass,third},law::{self,Guess,Replies},menu};

verus! {

// At a nominated public checkpoint insufficient bytes include an unreturned write.
// With k=0, even an empty public delta is a cut only if this round was executed.
pub open spec fn latch(delta:Bytes,k:int)->Guess {
    if 0<=k<=delta.len() {Some(delta.take(k))} else {None}
}
pub open spec fn directed<P>(h:joint::History<P>,bytes:spec_fn(P)->Bytes)->Bytes
    decreases h.len(),
{
    if h.len()==0 {Seq::empty()} else {directed(h.drop_last(),bytes)+bytes(h.last().public)}
}
pub proof fn appended<P>(h:joint::History<P>,round:joint::Round<P>,bytes:spec_fn(P)->Bytes)
    ensures directed(h.push(round),bytes)==directed(h,bytes)+bytes(round.public),
{
    assert(h.push(round).drop_last() =~= h);
}
pub type Next<P> = spec_fn(joint::History<P>)->Option<Bytes>;
pub open spec fn silent<P>(next:Next<P>)->joint::Env<P,Bytes>{
    |h:joint::History<P>| match next(h){None=>None,Some(u)=>Some((u,Seq::empty()))}
}
pub struct Reading {pub early:Guess,pub final_bytes:Bytes}
pub open spec fn threshold(n:nat,word:Bytes)->bool {word.len()==153+n}
pub open spec fn vote(x:u8,y:u8,k:int,r:Reading)->bool {
    pass(x,y,k,r.early) && threshold(third(x,y) as nat,r.final_bytes)
}

// A single suffix follows the very state and history returned at the header cut.
// All later observer commands have an empty public signal. The full host can still
// adapt to every public event, including information actually released by the world.
pub open spec fn reading<S,C,P,A>(world:joint::World<S,C,P,Bytes,A>,host:joint::Host<P,A>,
    state:S,past:joint::History<P>,x:u8,y:u8,signal:Bytes,coin:C,suffix:Seq<C>,
    next:Next<P>,bytes:spec_fn(P)->Bytes,k:int)->Reading
{
    let (after,q)=joint::advance(world,host,state,past,(law::private_body(x,y),signal),coin);
    let end=joint::run(world,silent(next),host,after,past.push(q),suffix);
    Reading{early:latch(bytes(q.public),k), final_bytes:directed(end,bytes)}
}

pub proof fn retained<S,C,P,A>(world:joint::World<S,C,P,Bytes,A>,host:joint::Host<P,A>,
    state:S,h:joint::History<P>,tape:Seq<C>,next:Next<P>,bytes:spec_fn(P)->Bytes)
    ensures directed(h,bytes).is_prefix_of(directed(joint::run(world,silent(next),host,state,h,tape),bytes)),
    decreases tape.len(),
{
    if tape.len()>0 {
        if let Some(cmd)=silent(next)(h) {
            let (after,q)=joint::advance(world,host,state,h,cmd,tape[0]);
            retained(world,host,after,h.push(q),tape.skip(1),next,bytes);
            appended(h,q,bytes);
            let a=directed(h,bytes);
            let b=directed(h.push(q),bytes);
            let c=directed(joint::run(world,silent(next),host,state,h,tape),bytes);
            assert forall|j:int| 0<=j<a.len() implies a[j]==#[trigger] c[j] by {assert(b[j]==a[j]);}
        }
    }
}
pub proof fn one_execution<S,C,P,A>(world:joint::World<S,C,P,Bytes,A>,host:joint::Host<P,A>,
    state:S,past:joint::History<P>,x:u8,y:u8,signal:Bytes,coin:C,suffix:Seq<C>,
    next:Next<P>,bytes:spec_fn(P)->Bytes,k:int)
    requires 0<=k<=4,directed(past,bytes).len()==88,
    ensures ({
        let r=reading(world,host,state,past,x,y,signal,coin,suffix,next,bytes,k);
        r.early matches Some(g) ==> r.final_bytes.len()>=88+k && g==r.final_bytes.subrange(88,88+k)
    }),
{
    let (after,q)=joint::advance(world,host,state,past,(law::private_body(x,y),signal),coin);
    let begin=past.push(q);
    retained(world,host,after,begin,suffix,next,bytes);appended(past,q,bytes);
    let a=directed(begin,bytes);
    let c=directed(joint::run(world,silent(next),host,after,begin,suffix),bytes);
    if bytes(q.public).len()>=k {
        assert forall|j:int| 0<=j<k implies #[trigger] c[88+j]==bytes(q.public)[j] by {assert(a[88+j]==c[88+j]);}
        let g=bytes(q.public).take(k);
        let piece=c.subrange(88,88+k);
        assert(c.len()>=88+k && piece.len()==k);
        assert forall|j:int| 0<=j<k implies #[trigger] piece[j]==g[j] by {
            assert(c[88+j]==bytes(q.public)[j]);
        }
        assert(g =~= piece);
    }
}

pub type Readings=spec_fn(u8,u8)->Reading;
pub open spec fn early(r:Readings)->Replies { |x:u8,y:u8|r(x,y).early }
pub open spec fn bounded(r:Readings,k:int,b:nat)->bool {law::hits(32,k,early(r))<=b}

// The release range is needed only at the early checkpoint. Terminal data may
// depend arbitrarily on the chosen length, adaptive suffix and private replies.
pub proof fn ideal_cut<F,M,K,T,P,A,D,L>(
    propose:joint::Propose<M,A,T,D>,fun:joint::Functionality<F,Bytes,A,D,K,L>,
    publish:joint::Publish<M,A,D,L,T,P>,host:joint::Host<P,A>,
    past:spec_fn(u8,u8)->joint::History<P>,signal:Bytes,states:spec_fn(u8,u8)->F,
    coins:spec_fn(u8,u8)->K,sim:M,t:T,next:Next<P>,suffix:spec_fn(u8,u8)->Seq<(K,T)>,
    bytes:spec_fn(P)->Bytes,k:int,releases:Seq<L>)
    requires 0<=k<=4,
        forall|x:u8,y:u8| x<32 ==> #[trigger] joint::host_history(past(x,y))==joint::host_history(past(0,0)),
        forall|x:u8,y:u8| #![trigger law::private_body(x,y)] x<32 ==> {
            let a=host(joint::host_history(past(0,0)),signal);
            releases.contains(fun(states(x,y),law::private_body(x,y),a,propose(sim,a,t),coins(x,y)).1)
        },
    ensures ({
        let w=joint::ideal(propose,fun,publish);
        let r=|x:u8,y:u8| reading(w,host,(states(x,y),sim),past(x,y),x,y,signal,(coins(x,y),t),suffix(x,y),next,bytes,k);
        bounded(r,k,releases.len()*menu::cap(k))
    }),
{
    let view=|p:P|latch(bytes(p),k);
    menu::actual(propose,fun,publish,host,past,signal,states,coins,sim,t,k,view,releases);
    let w=joint::ideal(propose,fun,publish);
    let r=|x:u8,y:u8| reading(w,host,(states(x,y),sim),past(x,y),x,y,signal,(coins(x,y),t),suffix(x,y),next,bytes,k);
    assert(early(r) =~= |x:u8,y:u8|view(joint::advance(w,host,(states(x,y),sim),past(x,y),
        (law::private_body(x,y),signal),(coins(x,y),t)).1.public));
}

pub open spec fn exchange_bytes(start:Bytes,end:Bytes)->Bytes {
    if start.len()<=end.len() {end.skip(start.len() as int)} else {Seq::empty()}
}

// The threshold is privately applied to this call's returned directed bytes.
// The body is the actual source argument. It is never a simulator input here.
pub fn private_exchange<A:Authority,P:nk::Primitives,N:Initiator<Handshake=nk::Handshake<P>>,I:effects::Io,D:effects::Hash>(
    provider:&mut Attested<A,N>,policy:policy::Policy,challenge:&[u8;32],offer:&mut[u8],
    io:&mut I,id:&[u8;8],body:&[u8],record:&mut[u8],encrypted:&mut[u8],incoming:&mut[u8],plaintext:&mut[u8])
    ->(result:Ghost<Option<source::Seen>>)
    ensures result@.is_some()==threshold(body.len() as nat,exchange_bytes(old(io).observed(), final(io).observed())),
        result@ matches Some(s) ==> s.wire==effects::frame(D::digest(s.ciphertext)@) && s.wire.len()==36
            && final(io).observed().skip((final(io).observed().len()-36) as int)==s.wire
            && s.first.take(32)==P::public_model(s.secret),
{
    source::exchange::<A,P,N,I,D>(provider,policy,challenge,offer,io,id,body,record,encrypted,incoming,plaintext)
}
}
