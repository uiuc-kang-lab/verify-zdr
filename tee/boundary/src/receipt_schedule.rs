//! Simulator for adaptive polling. Its only inputs are the public packet
//! oracle, leakage, scheduler and history. The cache is keyed by ciphertext.
use vstd::prelude::*;
use crate::{effects::Hash,receipt_attempts::{first,first_bound,origin,stable_origin},
    receipt_demand::{self,Input,Demand},receipt_gate,transcript::{self,History,Lane,Output,Poll,Schedule,Streams}};

verus! {
pub struct Shape {pub leak:receipt_gate::Leakage,pub request:Seq<u8>}
pub struct Public {
    pub announce:spec_fn(History,Lane)->Shape,
    pub response:spec_fn(History,Lane)->Seq<u8>,
}
pub open spec fn announced(p:Public,h:History,lane:Lane)->Input {
    let x=(p.announce)(origin(h,lane),lane);
    Input {leak:x.leak,request:x.request,received:Seq::empty()}
}
/// The response oracle can use all observations prior to the first poll that
/// enters this receipt's digest bytes. Earlier header-only polls do not bind it.
pub open spec fn first_digest(p:Public,h:History,lane:Lane)->nat decreases h.len() {
    if h.len()==0 {0} else {
        let prior=h.drop_last();let n=first_digest(p,prior,lane);let poll=h.last().poll;
        if n<prior.len() || (poll.lane==lane && load(announced(p,prior,lane),prior,poll).hashes()) {n}
        else {h.len()}
    }
}
pub open spec fn snapshot(p:Public,h:History,lane:Lane)->Input {
    let x=announced(p,h,lane);
    Input {leak:x.leak,request:x.request,received:(p.response)(h.take(first_digest(p,h,lane) as int),lane)}
}
proof fn digest_bound(p:Public,h:History,lane:Lane)
    ensures first_digest(p,h,lane)<=h.len(),
    decreases h.len(),
{if h.len()>0 {digest_bound(p,h.drop_last(),lane);}}

pub open spec fn load(p:Input,h:History,poll:Poll)->Demand {
    receipt_demand::demand(p,transcript::consumed(h,poll.lane),poll.limit)
}
pub open spec fn reference<D:Hash>(p:Public)->Streams {
    |h:History,l:Lane| {let x=snapshot(p,h,l);receipt_gate::simulate::<D>(x.leak,x.request,x.received)}
}
pub struct Use {pub inputs:Set<Seq<u8>>,pub lanes:Set<Lane>,pub hits:nat}
pub open spec fn add<E>(s:Set<E>,flag:bool,e:E)->Set<E> {if flag {s.insert(e)} else {s}}
pub open spec fn used(p:Public,h:History)->Use decreases h.len() {
    if h.len()==0 {Use {inputs:Set::empty(),lanes:Set::empty(),hits:0}} else {
        let prior=h.drop_last();let u=used(p,prior);let poll=h.last().poll;
        let x=snapshot(p,prior,poll.lane);let hit=load(x,prior,poll).hashes();
        Use {inputs:add(u.inputs,hit,x.received),lanes:add(u.lanes,hit,poll.lane),hits:u.hits+if hit {1nat}else{0nat}}
    }
}

proof fn earlier_input(p:Public,h:History,lane:Lane)
    requires used(p,h).lanes.contains(lane),
    ensures first(h,lane)<h.len(),first_digest(p,h,lane)<h.len(),used(p,h).inputs.contains(snapshot(p,h,lane).received),
    decreases h.len(),
{
    if h.len()>0 {
        let prior=h.drop_last();let step=h.last();
        assert(prior.push(step) =~= h);
        if used(p,prior).lanes.contains(lane) {earlier_input(p,prior,lane);}
        first_bound(prior,lane);
        stable_origin(prior,step,lane);
        digest_bound(p,prior,lane);
        if step.poll.lane==lane {
            assert(load(announced(p,prior,lane),prior,step.poll)==load(snapshot(p,prior,lane),prior,step.poll));
        }
        assert(first_digest(p,h,lane)==first_digest(p,prior,lane));
        assert(h.take(first_digest(p,h,lane) as int) =~= prior.take(first_digest(p,prior,lane) as int));
    }
}
pub proof fn distinct_inputs(p:Public,h:History)
    ensures used(p,h).inputs.len()<=used(p,h).lanes.len()<=used(p,h).hits<=h.len(),
    decreases h.len(),
{
    if h.len()>0 {
        let prior=h.drop_last();let poll=h.last().poll;let x=snapshot(p,prior,poll.lane);
        distinct_inputs(p,prior);
        if load(x,prior,poll).hashes() && used(p,prior).lanes.contains(poll.lane) {
            earlier_input(p,prior,poll.lane);
        }
    }
}
pub open spec fn visited(h:History)->Set<Lane> decreases h.len() {
    if h.len()==0 {Set::empty()} else {visited(h.drop_last()).insert(h.last().poll.lane)}
}
proof fn indexes(p:Public,h:History,lane:Lane)
    ensures visited(h).contains(lane) <==> first(h,lane)<h.len(),
        used(p,h).lanes.contains(lane) <==> first_digest(p,h,lane)<h.len(),
    decreases h.len(),
{
    if h.len()>0 {
        let prior=h.drop_last();let poll=h.last().poll;
        indexes(p,prior,lane);first_bound(prior,lane);digest_bound(p,prior,lane);
        if lane==poll.lane {assert(load(announced(p,prior,lane),prior,poll)==load(snapshot(p,prior,lane),prior,poll));}
    }
}
proof fn pinned_reply(p:Public,h:History,next:Output,lane:Lane)
    requires first_digest(p,h,lane)<h.len() || (next.poll.lane==lane && load(announced(p,h,lane),h,next.poll).hashes()),
    ensures snapshot(p,h.push(next),lane).received==snapshot(p,h,lane).received,
{
    digest_bound(p,h,lane);
    assert(h.push(next).drop_last() =~= h);
    assert(first_digest(p,h.push(next),lane)==first_digest(p,h,lane));
    assert(h.push(next).take(first_digest(p,h,lane) as int) =~= h.take(first_digest(p,h,lane) as int));
}
pub proof fn visited_bounds(p:Public,h:History)
    ensures used(p,h).lanes.subset_of(visited(h)),visited(h).len()<=h.len(),
    decreases h.len(),
{if h.len()>0 {visited_bounds(p,h.drop_last());}}

pub const EMPTY_DIGEST:&[u8;32]=b"\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0";
pub type Cache=Map<Seq<u8>,[u8;32]>;
pub struct Sim {
    pub view:History,pub shapes:Map<Lane,Shape>,pub replies:Map<Lane,Seq<u8>>,pub cache:Cache,
    pub announcements:nat,pub lookups:nat,pub calls:nat,
}
pub open spec fn valid<D:Hash>(p:Public,s:Sim)->bool {
    &&& s.announcements==s.shapes.dom().len() && s.shapes.dom()==visited(s.view)
    &&& s.lookups==s.replies.dom().len() && s.replies.dom()==used(p,s.view).lanes
    &&& s.calls==s.cache.dom().len() && s.cache.dom()==used(p,s.view).inputs
    &&& forall|l:Lane| s.shapes.dom().contains(l) ==> #[trigger] s.shapes[l]==(p.announce)(origin(s.view,l),l)
    &&& forall|l:Lane| s.replies.dom().contains(l) ==> #[trigger] s.replies[l]==snapshot(p,s.view,l).received
    &&& forall|k:Seq<u8>| s.cache.dom().contains(k) ==> #[trigger] s.cache[k]==D::digest(k)
}
pub open spec fn empty()->Sim {Sim {view:Seq::empty(),shapes:Map::empty(),replies:Map::empty(),cache:Map::empty(),
    announcements:0,lookups:0,calls:0}}
pub open spec fn step<D:Hash>(p:Public,s:Sim,poll:Poll)->Sim {
    let l=poll.lane;let new_lane=!s.shapes.dom().contains(l);
    let sh=if new_lane {(p.announce)(s.view,l)} else {s.shapes[l]};
    let d=load(Input {leak:sh.leak,request:sh.request,received:Seq::empty()},s.view,poll);
    let shapes=if new_lane {s.shapes.insert(l,sh)} else {s.shapes};
    let announcements=s.announcements+if new_lane {1nat}else{0nat};
    if !d.hashes() {
        Sim {view:s.view.push(Output {poll,bytes:d.bytes(*EMPTY_DIGEST)}),shapes,announcements,
            replies:s.replies,lookups:s.lookups,cache:s.cache,calls:s.calls}
    } else {
        let lookup=!s.replies.dom().contains(l);
        let ct=if lookup {(p.response)(s.view,l)} else {s.replies[l]};
        let fresh=!s.cache.dom().contains(ct);
        let value=if fresh {D::digest(ct)}else{s.cache[ct]};
        Sim {view:s.view.push(Output {poll,bytes:d.bytes(value)}),shapes,announcements,
            replies:if lookup {s.replies.insert(l,ct)}else{s.replies},lookups:s.lookups+if lookup{1nat}else{0nat},
            cache:if fresh {s.cache.insert(ct,value)}else{s.cache},calls:s.calls+if fresh {1nat}else{0nat}}
    }
}
pub open spec fn run<D:Hash>(p:Public,sched:Schedule,s:Sim,fuel:nat)->Sim decreases fuel {
    if fuel==0 {s} else {match sched(s.view) {
        None=>s,Some(poll)=>run::<D>(p,sched,step::<D>(p,s,poll),(fuel-1) as nat)
    }}
}
proof fn correct_step<D:Hash>(p:Public,s:Sim,poll:Poll)
    requires valid::<D>(p,s),
    ensures valid::<D>(p,step::<D>(p,s,poll)),step::<D>(p,s,poll).view==
        s.view.push(transcript::next(s.view,poll,reference::<D>(p)(s.view,poll.lane))),
{
    let h=s.view;let l=poll.lane;let x=snapshot(p,h,l);let d=load(x,h,poll);let t=step::<D>(p,s,poll);
    indexes(p,h,l);first_bound(h,l);digest_bound(p,h,l);
    if !s.shapes.dom().contains(l) {assert(origin(h,l) =~= h);}
    if !s.replies.dom().contains(l) {assert(h.take(first_digest(p,h,l) as int) =~= h);}
    assert(load(announced(p,h,l),h,poll)==d);
    receipt_demand::poll_bytes::<D>(x,h,poll);
    if !d.hashes() {
        assert(d.lo==0 && d.hi==0);receipt_demand::digest_free(d,*EMPTY_DIGEST,D::digest(x.received));
    }
    let output=transcript::next(h,poll,reference::<D>(p)(h,l));
    assert(t.view==h.push(output));
    assert(t.view.drop_last() =~= h);
    assert(t.shapes.dom() =~= visited(t.view));
    assert(t.replies.dom() =~= used(p,t.view).lanes);
    assert(t.cache.dom() =~= used(p,t.view).inputs);
    assert forall|k:Lane| t.shapes.dom().contains(k) implies #[trigger] t.shapes[k]==(p.announce)(origin(t.view,k),k) by {
        indexes(p,h,k);stable_origin(h,output,k);
    }
    assert forall|k:Lane| t.replies.dom().contains(k) implies #[trigger] t.replies[k]==snapshot(p,t.view,k).received by {
        indexes(p,h,k);pinned_reply(p,h,output,k);
    }
    assert forall|k:Seq<u8>| t.cache.dom().contains(k) implies #[trigger] t.cache[k]==D::digest(k) by {
        if k!=x.received {assert(s.cache.dom().contains(k));}
    }
}
pub proof fn correct<D:Hash>(p:Public,sched:Schedule,s:Sim,fuel:nat)
    requires valid::<D>(p,s),
    ensures valid::<D>(p,run::<D>(p,sched,s,fuel)),run::<D>(p,sched,s,fuel).view==
        transcript::run(reference::<D>(p),sched,s.view,fuel),
    decreases fuel,
{
    if fuel>0 {if let Some(poll)=sched(s.view) {
        correct_step::<D>(p,s,poll);
        correct::<D>(p,sched,step::<D>(p,s,poll),(fuel-1) as nat);
    }}
}
pub proof fn cached_budget<D:Hash>(p:Public,sched:Schedule,fuel:nat)
    ensures ({let s=run::<D>(p,sched,empty(),fuel);let u=used(p,s.view);
        s.view==transcript::run(reference::<D>(p),sched,Seq::empty(),fuel)
        && s.cache.dom()==u.inputs && s.calls==u.inputs.len() && s.replies.dom()==u.lanes && s.lookups==u.lanes.len()
        && s.shapes.dom()==visited(s.view) && s.announcements==visited(s.view).len() && s.lookups<=s.announcements<=s.view.len()
        && s.calls<=s.lookups<=u.hits<=s.view.len()}),
{
    correct::<D>(p,sched,empty(),fuel);
    let s=run::<D>(p,sched,empty(),fuel);
    distinct_inputs(p,s.view);visited_bounds(p,s.view);
    vstd::set_lib::lemma_len_subset(used(p,s.view).lanes,visited(s.view));
}
/// Two attempts with a 25-byte request ciphertext. The first poll ends after
/// the receipt length prefix. Both later polls expose one digest byte of the
/// same response, chosen after the initial history. They use one hash call.
#[verifier::rlimit(20)]
pub proof fn two_attempts_one_digest<D:Hash>()
    ensures ({
        let p=example();
        let a=Poll {lane:(0,false),limit:33};let b=Poll {lane:(1,false),limit:34};
        let tail=Poll {lane:(0,false),limit:1};
        let s1=step::<D>(p,empty(),a);let s2=step::<D>(p,s1,b);let s3=step::<D>(p,s2,tail);
        &&& s1.view.last().bytes.len()==33 && s1.calls==0 && s1.lookups==0 && s1.announcements==1
        &&& s2.view.last().bytes.len()==34 && s2.calls==1 && s2.lookups==1 && s2.announcements==2
        &&& s3.view.last().bytes.len()==1 && s3.calls==1 && s3.lookups==2 && s3.announcements==2
        &&& s3.view.last().bytes==D::digest(seq![9u8])@.take(1)
    }),
{
    reveal_with_fuel(transcript::consumed,3);
    let p=example();
    let a=Poll {lane:(0,false),limit:33};let b=Poll {lane:(1,false),limit:34};
    let tail=Poll {lane:(0,false),limit:1};
    let s1=step::<D>(p,empty(),a);
    assert(s1.view.len()==1 && s1.view[0].bytes.len()==33);
    assert(s1.view.last().poll==a);
    assert(s1.view.drop_last() =~= Seq::empty());
    assert(first_digest(p,s1.view,b.lane)==1);
    assert(s1.view.take(1) =~= s1.view);
    assert(snapshot(p,s1.view,b.lane).received==seq![9u8]);
    assert(transcript::consumed(s1.view,b.lane)==0);
    let s2=step::<D>(p,s1,b);
    assert(s2.view.drop_last() =~= s1.view);
    assert(s2.view.len()==2 && s2.view[1].bytes.len()==34);
    assert(s2.view.last().poll==b);
    assert(transcript::consumed(s2.view,a.lane)==33);
    assert(first_digest(p,s1.view,a.lane)==1);
    assert(first_digest(p,s2.view,a.lane)==2);
    assert(s2.view.take(2) =~= s2.view);
    assert(snapshot(p,s2.view,a.lane).received==seq![9u8]);
    let d=load(snapshot(p,s2.view,a.lane),s2.view,tail);
    assert(d.request.len()==0 && d.header.len()==0 && d.lo==0 && d.hi==1);
    assert(d.bytes(D::digest(seq![9u8])) =~= D::digest(seq![9u8])@.take(1));
}
pub open spec fn example()->Public {
    Public {announce:|h:History,l:Lane| Shape {leak:receipt_gate::Leakage {request:true,receipt:true,written:65},
        request:Seq::new(25,|i:int| 0u8)},
        response:|h:History,l:Lane| if h.len()==0 {seq![8u8]} else {seq![9u8]}}
}

}
