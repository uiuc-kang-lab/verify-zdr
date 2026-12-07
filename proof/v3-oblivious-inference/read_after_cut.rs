//! Two different cursors at a checkpoint: released record and spent transport.
use crate::{joint as j,read_authenticated_body as body,public_dispatcher as dispatch,
    checkpoint_queue::Queue,receipt_transport_cut as transport,readiness_checkpoint::{Checkpoint,qualifying},
    read_progress_forecast as r,read_slack_forecast as slack,progress_forecast_game as game,
    isolated_qwen as app,isolated_counts as count,isolated_application as core,
    isolated_stream as st,read_risk as risk};
use date_boundary::{client::{PaddedAwaiting,ReadResult},effects::{Hash,Io},noise_nk::Primitives};
use vstd::prelude::*;

verus! {
pub open spec fn exact<M,U,A,C,O>(record:Option<Seq<u8>>,bit:bool,driver:body::Driver<M,U,A,C,O>,m:M,
    e:j::Env<body::Row<O>,U>,f:j::Host<body::Row<O>,A>,h:j::History<body::Row<O>>,coins:Seq<C>)->bool {
    j::run(body::byte_world(driver),e,f,(m,body::buffer(record)),h,coins)==
    j::run(body::count_world(driver),e,f,(m,body::counter(bit)),h,coins)
}
// Only a reached genuine cutoff discloses a bit. A later notification
// attempt can fail independently.
pub fn genuine<P:Primitives,I:Io,D:Hash,M,U,A,C,O>(awaiting:PaddedAwaiting<P>,io:&mut I,
    wire:&mut[u8;50],scratch:&mut[u8],dest:&mut[u8],
    Ghost(at):Ghost<Option<nat>>,Ghost(cut):Ghost<nat>,Ghost(gate):Ghost<nat>,Ghost(q):Ghost<Queue>,
    Ghost(p):Ghost<dispatch::Phase>,Ghost(op):Ghost<Option<dispatch::Opportunity>>,
    Ghost(driver):Ghost<body::Driver<M,U,A,C,O>>,Ghost(m):Ghost<M>,Ghost(e):Ghost<j::Env<body::Row<O>,U>>,
    Ghost(f):Ghost<j::Host<body::Row<O>,A>>,Ghost(h):Ghost<j::History<body::Row<O>>>,Ghost(coins):Ghost<Seq<C>>)->(out:ReadResult)
    requires awaiting.valid(),
    ensures ({
        let raw=P::open_model(awaiting.transport().receive_key(),0,Seq::empty(),final(wire)@.skip(4)).unwrap();
        let delivered=out is Delivered;
        let candidate=delivered && 256*(raw[2] as int)+raw[3] as int==26 && raw[13]==0 && qualifying(raw.subrange(14,30));
        let actual=dispatch::Phase{receipt:if delivered {at} else {None},record:if candidate {at} else {None},..p};
        let pulse=dispatch::view(q,actual,cut,gate,op).0;
        &&& !transport::response_slot_available(awaiting) ==>
            !delivered && final(io).observed()==old(io).observed()
        &&& delivered ==> final(io).observed().len()==old(io).observed().len()+36
        &&& I::complete_by_count() ==> (delivered==(final(io).observed().len()==old(io).observed().len()+36))
        &&& pulse.is_some()==p.reached
        &&& exact(body::released(out,final(dest)@,at,cut,p.reached),pulse==Some(true),driver,m,e,f,h,coins)
    }),
{
    let out=transport::genuine_response_cut::<P,I,D>(awaiting,io,wire,scratch,dest,
        Ghost(at),Ghost(cut),Ghost(gate),Ghost(q),Ghost(p),Ghost(op));
    proof {
        let record=body::released(out,dest@,at,cut,p.reached);
        assert(record.is_some()==(p.reached && transport::genuine_slot(out,dest@,at,cut)));
        body::ticket(record,driver,m,e,f,h,coins);
    }
    out
}
pub open spec fn record_bytes(record:Option<[u8;16]>)->Option<Seq<u8>> {
    match record {Some(v)=>Some(v@),None=>None}
}
// On the receipt-gated owner path, only a fresh checkpoint emits a pulse.
pub fn owner<P:Primitives,I:Io,D:Hash,M,U,A,C,O>(awaiting:PaddedAwaiting<P>,io:&mut I,
    wire:&mut[u8;50],scratch:&mut[u8],dest:&mut[u8],slot:&mut Checkpoint,completed_at:u64,observed_at:u64,
    Ghost(driver):Ghost<body::Driver<M,U,A,C,O>>,
    Ghost(m):Ghost<M>,Ghost(e):Ghost<j::Env<body::Row<O>,U>>,Ghost(f):Ghost<j::Host<body::Row<O>,A>>,
    Ghost(h):Ghost<j::History<body::Row<O>>>,Ghost(coins):Ghost<Seq<C>>)
    ->(out:(Option<bool>,Option<[u8;16]>))
    requires awaiting.valid(),
        completed_at<=observed_at,
    ensures final(slot).consumed()==(old(slot).consumed() || observed_at>=old(slot).cut()),
        final(slot).cut()==old(slot).cut(),final(slot).pending()==old(slot).pending(),
        out.0.is_some()==(!old(slot).consumed() && observed_at>=old(slot).cut()),out.0.is_none() ==> out.1.is_none(),
        exact(record_bytes(out.1),out.0==Some(true),driver,m,e,f,h,coins),
{
    let out=transport::counted_worker::<P,I,D>(awaiting,io,wire,scratch,dest,slot,completed_at,observed_at);
    proof {body::ticket(record_bytes(out.1),driver,m,e,f,h,coins);}
    out
}

// Start immediately AFTER the true cutoff row on the original transport.
// That row's own read can still carry bytes.
pub proof fn spent<M,A,T,O,F,N,V,K,D,L>(weights:Seq<f32>,plan:risk::ClockPlan<M,A,T,O>,
    effect:risk::Effect<M,A,bool,T>,encode:count::Packet<bool>,done:core::Finish<bool>,addr:j::Address,
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,base:j::Publish<N,A,D,L,V,r::Residual<O>>,
    env:j::Env<r::Row<O>,st::Request>,host:j::Host<r::Row<O>,A>,s:risk::Left<M>,fs:F,ms:N,
    h:j::History<r::Row<O>>,low:nat,first:(bool,T),lc:Seq<(bool,T)>,rc:Seq<(K,V)>)
    requires r::accounted(s,low),env(h).is_some(),({
        let w=r::world(app::actual(weights,plan,effect,encode,done,addr));
        let (next,row)=j::advance(w,host,s,h,env(h).unwrap(),first);
        &&& row.public.1.2==Some(true)
        &&& game::residual(w,j::ideal(p,fun,base),env,host,next,(fs,ms),h.push(row),lc,rc)
    }),
    ensures ({
        let w=r::world(app::actual(weights,plan,effect,encode,done,addr));
        let (next,row)=j::advance(w,host,s,h,env(h).unwrap(),first);let history=h.push(row);
        &&& low+row.public.0==16
        &&& j::run(w,env,host,next,history,lc)==j::run(j::ideal(slack::propose(p),fun,slack::publish(base)),
            env,host,(fs,(ms,slack::variable_start(0,0,0))),history,rc)
    }),
{
    let w=r::world(app::actual(weights,plan,effect,encode,done,addr));let cmd=env(h).unwrap();
    let (next,row)=j::advance(w,host,s,h,cmd,first);let more=h.push(row);
    let coins=seq![first]+lc;
    r::cutoff_counts(weights,plan,effect,encode,done,addr,env,host,s,h,low,coins);
    assert(coins[0]==first && coins.skip(1) =~= lc);
    let path=game::path(w,env,host,s,h,low,coins);
    assert(path.first().1==low+row.public.0 && path.first().0.1.2==Some(true));
    assert(low+row.public.0==16);
    assert(path.drop_first() =~= game::path(w,env,host,next,more,16,lc));
    let deck=slack::variable_start(0,0,0);
    slack::zero_path(deck,path.drop_first());
    slack::replay(w,p,fun,base,env,host,next,fs,ms,more,16,deck,lc,rc);
}
}
