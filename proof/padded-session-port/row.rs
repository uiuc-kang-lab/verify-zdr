//! Match each returned session fragment to the selected alternate worker row.
use vstd::prelude::*;
use confined_boundary::noise_nk::Primitives;
use roster::{Direction,workers as w,two,product::rows};
use crate::{flights::session::{Request,lane::Lane},application,port::{self,Reply,Read},slots,generator};
#[cfg(verus_keep_ghost)] use confined_boundary::composition::Transport;
verus! {
pub open spec fn request<P:Primitives>(q:Request<P>,worker:w::Worker,h:w::Views,j:nat)->bool {
    let f=(worker.choose)(h);let a=two::start(worker.law,f);let k=slots::keys::<P>(a,j);
    let v=w::view::<P>(worker,h,j,false);let pol=(f.policies)(rows::context(worker.law,j));
    let ctx=(pol.application)(v.history);let cap=q.left().approval().max_request;
    &&& v.traffic.is_some() && slots::selects(ctx.0,Direction::Initiator,cap)
    &&& q.left().transport().send_key()==k.0 && slots::agrees::<P>(k.0,Direction::Initiator,cap)
}
pub open spec fn response<P:Primitives>(q:Request<P>,worker:w::Worker,h:w::Views,j:nat)->bool {
    let f=(worker.choose)(h);let a=two::start(worker.law,f);let k=slots::keys::<P>(a,j);
    let v=w::view::<P>(worker,h,j,false);let pol=(f.policies)(rows::context(worker.law,j));
    let ctx=(pol.application)(v.history);let cap=q.left().approval().max_response;
    &&& request::<P>(q,worker,h,j)
    &&& slots::selects((ctx.1)(Some(q.buffer().wire())),Direction::Responder,cap)
    &&& q.right().channel().unwrap().send_key()==k.1 && slots::agrees::<P>(k.1,Direction::Responder,cap)
}
pub proof fn first<P:Primitives>(q:Request<P>,worker:w::Worker,h:w::Views,j:nat)
    requires q.valid(),request::<P>(q,worker,h,j),
    ensures w::view::<P>(worker,h,j,false).traffic.unwrap().0==Some(q.buffer().wire()),
{}
pub proof fn second<P:Primitives>(q:Request<P>,worker:w::Worker,h:w::Views,j:nat)
    requires q.valid(),response::<P>(q,worker,h,j),
    ensures w::view::<P>(worker,h,j,false).traffic.unwrap().1==Some(generator::frame::<P>(
        q.right().channel().unwrap().send_key(),Direction::Responder,q.left().approval().max_response)),
{first::<P>(q,worker,h,j);}
pub open spec fn original<P:Primitives>(lane:Lane<P>)->Request<P>{
    match lane.request(){Some(q)=>q,None=>lane.response().unwrap().source()}
}
pub fn served<P:Primitives>(lane:&mut Lane<P>,k:Read,Ghost(worker):Ghost<w::Worker>,Ghost(h):Ghost<w::Views>,
    Ghost(j):Ghost<nat>,Ghost(l):Ghost<application::State>)->(out:Reply)
    requires old(lane).valid(),old(lane).current(k) || old(lane).advance(k),
        k.socket<l.0.len(),l.0[k.socket as int]==w::view::<P>(worker,h,j,false),
        if k.phase==3 {request::<P>(original(*old(lane)),worker,h,j)}else{response::<P>(original(*old(lane)),worker,h,j)},
    ensures final(lane).valid(),
        old(lane).current(k) || final(lane).response().is_some() ==> port::supplied_part(l,k,port::result(k,Some(out))),
        old(lane).advance(k) && final(lane).response().is_none() ==> port::result(k,Some(out)).is_none(),
{
    let ghost oldlane=*lane;let ghost q=original(*lane);
    let out=lane.read(k);
    proof{
        if oldlane.current(k) || lane.response().is_some() {
            if k.phase==3 {first::<P>(q,worker,h,j);}else{second::<P>(q,worker,h,j);}
            let v=w::view::<P>(worker,h,j,false);
            assert(port::worker_part(v,k,port::result(k,Some(out))));
            port::address_row(l,k,port::result(k,Some(out)),v);
        }
    }
    out
}
pub open spec fn aligned<P:Primitives>(lane:Lane<P>,w:w::Worker,h:w::Views,j:nat)->bool{
    (lane.request().is_some() || lane.response().is_some()) ==> response(original(lane),w,h,j)
}
// A failed protected activation has a pending tagged reply. An unrelated command preserves the lane.
pub fn step<P:Primitives>(lane:&mut Lane<P>,k:Read,Ghost(worker):Ghost<w::Worker>,Ghost(h):Ghost<w::Views>,Ghost(j):Ghost<nat>)
    ->(out:Reply)
    requires old(lane).valid(),aligned(*old(lane),worker,h,j),
    ensures final(lane).valid(),final(lane).owner()==old(lane).owner(),aligned(*final(lane),worker,h,j),
        port::result(k,Some(out)).is_some() ==> k.socket==old(lane).owner()
            && port::worker_part(w::view::<P>(worker,h,j,false),k,port::result(k,Some(out))),
        !old(lane).current(k) && !old(lane).advance(k) ==> *final(lane)==*old(lane) && port::result(k,Some(out)).is_none(),
{
    let ghost previous=*lane;let ghost q=original(previous);
    let out=lane.read(k);
    proof{
        if port::result(k,Some(out)).is_some() {
            if k.phase==3 {first::<P>(q,worker,h,j);}else{second::<P>(q,worker,h,j);}
            assert(port::worker_part(w::view::<P>(worker,h,j,false),k,port::result(k,Some(out))));
        }
    }
    out
}
pub fn reads<P:Primitives>(lane:&mut Lane<P>,commands:&[Read],Ghost(worker):Ghost<w::Worker>,Ghost(h):Ghost<w::Views>,Ghost(j):Ghost<nat>)
    ->(out:Vec<Reply>)
    requires old(lane).valid(),aligned(*old(lane),worker,h,j),
    ensures final(lane).valid(),final(lane).owner()==old(lane).owner(),aligned(*final(lane),worker,h,j),out.len()==commands.len(),
        forall|i:int|0<=i<commands.len() ==> {
            let k=commands@[i];let part=port::result(k,Some(#[trigger] out@[i]));
            part.is_some() ==> k.socket==old(lane).owner() && port::worker_part(w::view::<P>(worker,h,j,false),k,part)
        },
{
    let mut out=Vec::new();
    for i in 0..commands.len()
        invariant lane.valid(),aligned(*lane,worker,h,j),lane.owner()==old(lane).owner(),out.len()==i,
            forall|t:int|0<=t<i ==> {let k=commands@[t];let part=port::result(k,Some(#[trigger] out@[t]));
                part.is_some() ==> k.socket==lane.owner() && port::worker_part(w::view::<P>(worker,h,j,false),k,part)},
    {
        let k=commands[i];let r=step(lane,k,Ghost(worker),Ghost(h),Ghost(j));out.push(r);
    }
    out
}
}
