//! Pull stopped endpoint votes back to one public observer on packet records.
use vstd::prelude::*;
use confined_boundary::{effects::{Hash,Io},composition::Handler,noise_nk::Primitives};
#[cfg(verus_keep_ghost)]
use confined_boundary::{effects::Call,finite_oracle as law,receipt_channel_hybrid as channel,packet_game as packet};
use crate::{client,issued,finite::Finite,pair,projection};

verus! {
#[derive(Clone,Copy,PartialEq,Eq)]
pub enum Side {Client,Server}
pub open spec fn width(s:Side,cap:u32)->nat {if s==Side::Client{(cap+34) as nat}else{(cap+33) as nat}}
pub type Cut<A>=spec_fn(A,Side,u32)->nat;
pub struct StoppedView {pub read:Seq<u8>,pub wrote:Seq<u8>,pub calls:Seq<Call>}
pub open spec fn observation(io:&Finite)->StoppedView {StoppedView{read:io.received(),wrote:io.observed(),calls:io.log()}}

pub struct Record<A>{pub label:A,pub side:Side,pub cap:u32,pub cipher:Option<Seq<u8>>}
pub type Observer<A>=spec_fn(A,Side,u32,Option<StoppedView>)->bool;
pub open spec fn supported<A>(r:Record<A>,policy:Cut<A>)->bool {
    &&& 1<=r.cap<=61440 && policy(r.label,r.side,r.cap)<width(r.side,r.cap)
    &&& r.cipher matches Some(c) ==> c.len()+4==width(r.side,r.cap)
}
pub open spec fn projected<A,D:Hash>(r:Record<A>,policy:Cut<A>)->Option<StoppedView> {
    match r.cipher {
        None=>None,
        Some(c)=>{
            let frame=packet::Export::Record{ciphertext:c}.observed::<D>();
            let prefix=frame.take(policy(r.label,r.side,r.cap) as int);
            Some(StoppedView{read:prefix,wrote:Seq::empty(),calls:seq![Call::Read(width(r.side,r.cap),prefix,false)]})
        },
    }
}
pub open spec fn tester<A,D:Hash>(policy:Cut<A>,observe:Observer<A>)->spec_fn(Record<A>)->bool {
    |r:Record<A>|observe(r.label,r.side,r.cap,projected::<A,D>(r,policy))
}

pub fn clients<P:Primitives,Q:Primitives,D:Hash,A>(first:client::PaddedAwaiting<P>,second:client::PaddedAwaiting<Q>,
    cap:u32,left:&[u8],right:&[u8],cut:usize,Ghost(label):Ghost<A>,Ghost(policy):Ghost<Cut<A>>,
    a:&mut pair::Buffers,b:&mut pair::Buffers)->(runs:(Finite,Finite))
    requires first.valid(),second.valid(),first.approval().max_response==cap,second.approval().max_response==cap,1<=cap<=61440,
        old(a).input.len()==width(Side::Client,cap),old(b).input.len()==old(a).input.len(),
        left.len()+4==old(a).input.len(),right.len()==left.len(),
        cut==policy(label,Side::Client,cap)<width(Side::Client,cap),
    ensures Some(observation(&runs.0))==projected::<A,D>(Record{label,side:Side::Client,cap,cipher:Some(left@)},policy),
        Some(observation(&runs.1))==projected::<A,D>(Record{label,side:Side::Client,cap,cipher:Some(right@)},policy),
        crate::operations::zero(final(a).response@) && crate::operations::zero(final(b).response@),
{
    let l=projection::project(left,cut);let r=projection::project(right,cut);
    pair::clients::<P,Q,D>(first,second,l.bytes,r.bytes,a,b)
}
pub fn servers<P:Primitives,Q:Primitives,D:Hash,A,H:Handler,J:Handler>(
    first:issued::Ready<P>,second:issued::Ready<Q>,lh:&mut H,rh:&mut J,
    cap:u32,left:&[u8],right:&[u8],cut:usize,Ghost(label):Ghost<A>,Ghost(policy):Ghost<Cut<A>>,
    a:&mut pair::Buffers,b:&mut pair::Buffers)->(runs:(Finite,Finite))
    requires old(lh).ready(),old(rh).ready(),first.request_limit()==cap,second.request_limit()==cap,1<=cap<=61440,
        old(a).input.len()==width(Side::Server,cap),old(b).input.len()==old(a).input.len(),
        left.len()+4==old(a).input.len(),right.len()==left.len(),
        cut==policy(label,Side::Server,cap)<width(Side::Server,cap),
    ensures Some(observation(&runs.0))==projected::<A,D>(Record{label,side:Side::Server,cap,cipher:Some(left@)},policy),
        Some(observation(&runs.1))==projected::<A,D>(Record{label,side:Side::Server,cap,cipher:Some(right@)},policy),
        final(lh).calls()==old(lh).calls() && final(rh).calls()==old(rh).calls(),
        pair::erased(final(a)) && pair::erased(final(b)),
{
    let l=projection::project(left,cut);let r=projection::project(right,cut);
    pair::servers::<P,Q,H,J,D>(first,second,lh,rh,l.bytes,r.bytes,a,b)
}

pub struct Trial<A>{pub record:Record<A>,pub actual:Option<StoppedView>}
pub open spec fn certified<A,D:Hash>(d:law::Law<Trial<A>>,p:Cut<A>)->bool {
    forall|i:int| 0<=i<d.len() ==> ({
        let x=#[trigger] d[i].0;
        supported(x.record,p) && x.actual==projected::<A,D>(x.record,p)
    })
}
pub open spec fn packets<A>(d:law::Law<Trial<A>>)->law::Law<Record<A>> decreases d.len() {
    if d.len()==0{Seq::empty()}else{
        packets(d.drop_last()).push((d.last().0.record,d.last().1))
    }
}
pub open spec fn endpoint<A>(t:Observer<A>)->spec_fn(Trial<A>)->bool {
    |x:Trial<A>| t(x.record.label,x.record.side,x.record.cap,x.actual)
}
pub proof fn marginal<A,D:Hash>(d:law::Law<Trial<A>>,p:Cut<A>,t:Observer<A>)
    requires certified::<A,D>(d,p),
    ensures law::weight(packets(d))==law::weight(d),
        channel::wins(d,endpoint(t))==channel::wins(packets(d),tester::<A,D>(p,t)),
    decreases d.len(),
{
    if d.len()>0 {
        assert forall|i:int| 0<=i<d.drop_last().len() implies ({
            let x=#[trigger] d.drop_last()[i].0;
            supported(x.record,p) && x.actual==projected::<A,D>(x.record,p)
        }) by {assert(d.drop_last()[i]==d[i]);}
        marginal::<A,D>(d.drop_last(),p,t);
        assert(packets(d).drop_last() =~= packets(d.drop_last()));
        assert(d.last()==d[d.len()-1]);
    }
}
/// The same cut and observer are used on separate arms. Original challenge
/// eligibility, the two sampled marginals and their masses are explicit.
pub proof fn both<A,D:Hash>(l:law::Law<Trial<A>>,r:law::Law<Trial<A>>,p:Cut<A>,t:Observer<A>)
    requires certified::<A,D>(l,p),certified::<A,D>(r,p),
    ensures ({
        let source=endpoint(t);let test=tester::<A,D>(p,t);
        &&& channel::wins(l,source)==channel::wins(packets(l),test)
        &&& channel::wins(r,source)==channel::wins(packets(r),test)
        &&& law::weight(l)==law::weight(packets(l)) && law::weight(r)==law::weight(packets(r))
        &&& (law::weight(l)==law::weight(r) && law::weight(l)>0 ==>
            channel::guess(channel::wins(l,source),channel::wins(r,source),law::weight(l))==
            channel::guess(channel::wins(packets(l),test),channel::wins(packets(r),test),law::weight(packets(l))))
    }),
{marginal::<A,D>(l,p,t);marginal::<A,D>(r,p,t);}
}
