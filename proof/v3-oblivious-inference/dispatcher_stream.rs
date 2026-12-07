//! Ordered private text bytes accepted after a positive dispatch.
use crate::{public_dispatcher as dispatch,queue_publication as port,release_jitter};
use confined_boundary::stdout::{authorize,ReleaseError,Sink};
use confined_inference::v3_wire as wire;
use vstd::prelude::*;

verus! {
pub open spec fn enabled_text(allowed:bool,record:Seq<u8>)->Option<Seq<u8>> {
    if allowed {port::text(record)} else {None}
}

// Compose the actual parser, tokenizer and writer contracts. The ghost
// payload is the record's text, including a successful empty answer.
pub fn write_record<S:Sink>(allowed:bool,record:&[u8;wire::RESPONSE_BYTES],output:&mut [u8;1024],sink:&mut S)
    ->(out:Option<Result<(),ReleaseError<S::Error>>>)
    ensures ({
        let body=enabled_text(allowed,record@);
        &&& out.is_some()==body.is_some()
        &&& match out {
            None=>final(sink).written()==old(sink).written() && final(sink).flushes()==old(sink).flushes(),
            Some(Ok(())) | Some(Err(ReleaseError::Flush(_)))=>
                final(sink).written()==old(sink).written()+body.unwrap()
                    && final(sink).flushes()==old(sink).flushes()+1,
            _=>(exists|k:int| 0<=k<body.unwrap().len() &&
                final(sink).written()==old(sink).written()+body.unwrap().take(k))
                    && final(sink).flushes()==old(sink).flushes(),
        }
    }),
{
    if !allowed {return None;}
    let n=port::client_text(record,output)?;
    let bytes=&output[..n];
    assert(bytes@ =~= output@.take(n as int));
    let authorized=authorize(true,bytes).unwrap();
    assert(authorized.payload()==port::text(record@).unwrap());
    let ghost body=authorized.payload();
    let result=authorized.write_to(sink);
    proof {
        match result {
            Err(ReleaseError::WriteZero) | Err(ReleaseError::Write(_))=>{
                let k=choose|k:int| 0<=k<body.len() &&
                    sink.written()==old(sink).written()+body.take(k);
                assert(sink.written()==old(sink).written()+enabled_text(allowed,record@).unwrap().take(k));
            },
            _=>{},
        }
    }
    Some(result)
}

// One addressed stream, from its beginning. Each position is the end of
// the next contiguous read. Metadata (e.g. EOF, errno, time) stays in H.
pub open spec fn legal(xs:Seq<nat>,pos:nat,size:nat)->bool decreases xs.len() {
    pos<=size && (xs.len()==0 || (pos<=xs[0]<=size && legal(xs.drop_first(),xs[0],size)))
}
pub open spec fn chunks(body:Seq<u8>,xs:Seq<nat>,pos:nat)->Seq<Seq<u8>> decreases xs.len() {
    if xs.len()==0 {Seq::empty()} else {
        seq![body.subrange(pos as int,xs[0] as int)]+chunks(body,xs.drop_first(),xs[0])
    }
}

// Equal positions force equal chunks if both texts exist. When one arm
// withholds text it cannot produce any positive-length chunk.
proof fn positions(l:Seq<u8>,r:Seq<u8>,a:Seq<nat>,b:Seq<nat>,pos:nat)
    requires legal(a,pos,l.len()),legal(b,pos,r.len()),l==r || l.len()==0 || r.len()==0,
    ensures (chunks(l,a,pos)==chunks(r,b,pos))==(a==b),
    decreases a.len()+b.len(),
{
    if a.len()>0 && b.len()>0 {
        let x=chunks(l,a,pos);
        let y=chunks(r,b,pos);
        assert(x[0]==l.subrange(pos as int,a[0] as int));
        assert(y[0]==r.subrange(pos as int,b[0] as int));
        if a[0]==b[0] {
            if l!=r {assert(x[0] =~= y[0]);}
            positions(l,r,a.drop_first(),b.drop_first(),a[0]);
            assert(x.drop_first() =~= chunks(l,a.drop_first(),a[0]));
            assert(y.drop_first() =~= chunks(r,b.drop_first(),b[0]));
            assert(x =~= seq![x[0]]+x.drop_first());
            assert(y =~= seq![y[0]]+y.drop_first());
            assert(a =~= seq![a[0]]+a.drop_first());
            assert(b =~= seq![b[0]]+b.drop_first());
        } else {
            assert(x[0].len()!=y[0].len());
        }
    } else if a.len()==0 && b.len()==0 {
        assert(a =~= b);
    } else if a.len()>0 {
        assert(chunks(l,a,pos).len()>0);
    } else {
        assert(chunks(r,b,pos).len()>0);
    }
}

pub struct Stream<H> {
    pub pair:port::GeneratedPair<H>,pub left_ends:Seq<nat>,pub right_ends:Seq<nat>,
}
pub open spec fn body<H>(s:Stream<H>,actual:bool)->Seq<u8> {
    let p=s.pair;
    let v=dispatch::stopped(p.epoch,actual).0;
    // Partial I/O may precede completed private delivery, so do not gate on
    // final_view's progress flag. Cover needs the positive observation too.
    let allowed=port::returned_positive(v) && p.port.owner==p.port.dest && (actual || p.port.observed_positive);
    enabled_text(allowed,if actual {p.left} else {p.right}).unwrap_or(Seq::empty())
}
pub open spec fn valid<H>(s:Stream<H>)->bool {
    port::generated_pair(s.pair) && legal(s.left_ends,0,body(s,true).len())
        && legal(s.right_ends,0,body(s,false).len())
}
pub open spec fn observed<H>(s:Stream<H>,actual:bool)->(port::DeliveredView<H>,Seq<Seq<u8>>) {
    (port::final_view(s.pair,actual),chunks(body(s,actual),if actual {s.left_ends} else {s.right_ends},0))
}
pub open spec fn difference<H>(s:Stream<H>)->bool {
    port::charged(s.pair) || s.left_ends!=s.right_ends
}
pub proof fn stream_cut<H>(s:Stream<H>)
    requires valid(s),
    ensures (observed(s,true)!=observed(s,false))==difference(s),
{
    let p=s.pair;
    port::dispatcher_text_cut(p.epoch,p.port,p.weights,p.request,p.left,p.right,p.stop_l,p.stop_r);
    if p.stop_l {assert(port::text(p.left).is_none());}
    if p.stop_r {assert(port::text(p.right).is_none());}
    if !p.stop_l && !p.stop_r {port::canonical(p.weights,p.request,p.left,p.right,false);}
    positions(body(s,true),body(s,false),s.left_ends,s.right_ends,0);
}

pub proof fn stream_bound<H>(n:nat,row:spec_fn(nat)->Stream<H>,
    test:spec_fn((port::DeliveredView<H>,Seq<Seq<u8>>))->bool)
    requires forall|i:nat| i<n ==> valid(#[trigger] row(i)),
    ensures ({
        let l=|i:nat| test(observed(row(i),true));
        let r=|i:nat| test(observed(row(i),false));
        let cost=release_jitter::line(0,n,|i:nat| difference(row(i)));
        &&& release_jitter::line(0,n,l)<=release_jitter::line(0,n,r)+cost
        &&& release_jitter::line(0,n,r)<=release_jitter::line(0,n,l)+cost
    }),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        stream_bound(i,row,test);
        stream_cut(row(i));
    }
}

// A sufficient condition on completed positive reads: each returns as much
// of the remaining answer as its demand allows. A stop may truncate either
// history. Upstream write calls and exact arrival times can still differ.
pub type Demand=spec_fn(nat)->nat; // next demand at this read index
pub open spec fn filled(xs:Seq<nat>,pos:nat,size:nat,index:nat,demand:Demand)->bool decreases xs.len() {
    xs.len()==0 || ({
        let next=if pos+demand(index)<size {pos+demand(index)} else {size};
        pos<next && xs[0]==next && filled(xs.drop_first(),next,size,index+1,demand)
    })
}

proof fn same_ends(a:Seq<nat>,b:Seq<nat>,pos:nat,l:nat,r:nat,index:nat,demand:Demand)
    requires a.len()==b.len(),l==r || l==0 || r==0,
        filled(a,pos,l,index,demand),filled(b,pos,r,index,demand),
    ensures a==b,
    decreases a.len(),
{
    if a.len()>0 {
        assert(l==r);
        same_ends(a.drop_first(),b.drop_first(),a[0],l,r,index+1,demand);
        assert(a =~= seq![a[0]]+a.drop_first());
        assert(b =~= seq![b[0]]+b.drop_first());
    } else {assert(a =~= b);}
}

pub proof fn filled_stream_cut<H>(s:Stream<H>,demand:Demand)
    requires valid(s),filled(s.left_ends,0,body(s,true).len(),0,demand),
        filled(s.right_ends,0,body(s,false).len(),0,demand),
    ensures (observed(s,true)!=observed(s,false))==
        (port::charged(s.pair) || s.left_ends.len()!=s.right_ends.len()),
{
    stream_cut(s);
    let p=s.pair;
    if p.stop_l {assert(port::text(p.left).is_none());}
    if p.stop_r {assert(port::text(p.right).is_none());}
    if !p.stop_l && !p.stop_r {port::canonical(p.weights,p.request,p.left,p.right,false);}
    if s.left_ends.len()==s.right_ends.len() {
        same_ends(s.left_ends,s.right_ends,0,body(s,true).len(),body(s,false).len(),0,demand);
    }
}
}

verus! {
// Two observed return timelines with matching positive chunks. Normalize to
// the respective public target. At tick t, a return stamped t is included.
pub open spec fn ordered(ts:Seq<nat>)->bool {
    forall|i:int,j:int| 0<=i<=j<ts.len() ==> #[trigger] ts[i]<=#[trigger] ts[j]
}
pub open spec fn completed(ts:Seq<nat>,t:nat)->nat decreases ts.len() {
    if ts.len()==0 {0} else if ts.last()<=t {ts.len()} else {completed(ts.drop_last(),t)}
}
pub open spec fn in_window(a:Seq<nat>,b:Seq<nat>,t:nat)->bool decreases a.len() {
    a.len()>0 && ((a.last()<=t)!=(b.last()<=t) || in_window(a.drop_last(),b.drop_last(),t))
}
pub proof fn stopped_reads(a:Seq<nat>,b:Seq<nat>,t:nat)
    requires a.len()==b.len(),ordered(a),ordered(b),
    ensures completed(a,t)<=a.len(),completed(b,t)<=b.len(),
        (completed(a,t)!=completed(b,t))==in_window(a,b,t),
    decreases a.len(),
{
    if a.len()>0 {
        let x=a.drop_last();
        let y=b.drop_last();
        assert(ordered(x));
        assert(ordered(y));
        stopped_reads(x,y,t);
        if a.last()<=t && b.last()<=t && x.len()>0 {
            assert(x.last()==a[a.len()-2] && y.last()==b[b.len()-2]);
            assert(x.last()<=a.last() && y.last()<=b.last());
        }
    }
}
}

verus! {
pub open spec fn earlier(a:Seq<nat>,b:Seq<nat>)->bool {
    a.len()==b.len() && forall|i:int| 0<=i<a.len() ==> #[trigger] a[i]<=#[trigger] b[i]
}
pub proof fn read_count_order(a:Seq<nat>,b:Seq<nat>,t:nat)
    requires earlier(a,b),
    ensures completed(b,t)<=completed(a,t)<=a.len(),
    decreases a.len(),
{
    if a.len()>0 {
        assert(earlier(a.drop_last(),b.drop_last()));
        assert(a.last()<=b.last());
        read_count_order(a.drop_last(),b.drop_last(),t);
    }
}

pub proof fn bracketed_cut(ls:Seq<nat>,l:Seq<nat>,le:Seq<nat>,rs:Seq<nat>,r:Seq<nat>,re:Seq<nat>,t:nat)
    requires earlier(ls,l),earlier(l,le),earlier(rs,r),earlier(r,re),
    ensures ({
        let low=completed(le,t); let high=completed(ls,t);
        let other_low=completed(re,t); let other_high=completed(rs,t);
        let different=completed(l,t)!=completed(r,t);
        &&& high<other_low || other_high<low ==> different
        &&& different ==> high!=other_low || other_high!=low
    }),
{
    read_count_order(ls,l,t);read_count_order(l,le,t);
    read_count_order(rs,r,t);read_count_order(r,re,t);
}
}

verus! {
// Earliest possible cover payload after its addressed handoff. The clamped
// timeline is a mathematical optimum allowing multiple returns in one tick.
pub open spec fn clamp(ts:Seq<nat>,gate:nat)->Seq<nat> {
    ts.map(|_:int,t:nat| if t<gate {gate} else {t})
}

proof fn first_return(ts:Seq<nat>,t:nat)
    requires ordered(ts),ts.len()>0,
    ensures (completed(ts,t)>0)==(ts[0]<=t),
    decreases ts.len(),
{
    if ts.len()>1 {
        assert(ordered(ts.drop_last()));
        first_return(ts.drop_last(),t);
        assert(ts.drop_last()[0]==ts[0]);
        assert(ts[0]<=ts.last());
    } else {
        assert(ts.last()==ts[0]);
        assert(completed(ts.drop_last(),t)==0);
    }
}

pub proof fn clamped_returns(ts:Seq<nat>,gate:nat,t:nat)
    ensures completed(clamp(ts,gate),t)==if t<gate {0nat} else {completed(ts,t)},
    decreases ts.len(),
{
    if ts.len()>0 {
        let xs=clamp(ts,gate);
        assert(xs.drop_last() =~= clamp(ts.drop_last(),gate));
        assert(xs.last()==if ts.last()<gate {gate} else {ts.last()});
        clamped_returns(ts.drop_last(),gate,t);
    }
}

pub proof fn handoff_floor(a:Seq<nat>,b:Seq<nat>,gate:nat,t:nat)
    requires ordered(a),ordered(b),a.len()>0,b.len()==a.len(),b[0]>=gate,
    ensures ({
        let unavoidable=a[0]<=t<gate;
        &&& unavoidable ==> completed(a,t)!=completed(b,t)
        &&& (completed(a,t)!=completed(clamp(a,gate),t))==unavoidable
        &&& ordered(clamp(a,gate)) && clamp(a,gate)[0]>=gate
    }),
{
    first_return(a,t);
    first_return(b,t);
    clamped_returns(a,gate,t);
    assert forall|i:int,j:int| 0<=i<=j<clamp(a,gate).len() implies
        #[trigger] clamp(a,gate)[i]<=#[trigger] clamp(a,gate)[j] by {
        assert(a[i]<=a[j]);
    }
}
}

verus! {
// A snapshot records completed public phases, notification receipt, and
// completed private reads (including the final EOF read).
pub proof fn joint_stopped_snapshot(
    f:Seq<nat>,g:Seq<nat>,n:nat,m:nat,r:Seq<nat>,s:Seq<nat>,t:nat)
    requires ordered(f),ordered(g),f.len()==g.len(),
        ordered(r),ordered(s),r.len()==s.len(),
    ensures ((completed(f,t),n<=t,completed(r,t))!=(completed(g,t),m<=t,completed(s,t)))
        == (in_window(f,g,t) || ((n<=t)!=(m<=t)) || in_window(r,s,t)),
{
    stopped_reads(f,g,t);
    stopped_reads(r,s,t);
}
}

verus! {
// A labelled completion keeps its recorded time once it is visible.
pub open spec fn stamped(at:nat,stop:nat)->Option<nat> {
    if at<=stop {Some(at)} else {None}
}
pub proof fn retained_timestamp(a:nat,b:nat,t:nat)
    ensures (stamped(a,t)!=stamped(b,t))==(a!=b && (a<=t || b<=t)),
{}
}

verus! {
// Model the return of the request send as time zero on each local clock.
// 'entry' is the relay's timestamp immediately before its response read.
pub proof fn response_entry_after_signal(signal:nat,wake:nat,decoder:nat,genuine:nat,entry:nat,t:nat)
    requires signal<=wake<=decoder,
    ensures ({
        let earliest=if genuine<signal {signal} else {genuine};
        &&& earliest>=signal
        &&& ((earliest<=t)!=(genuine<=t))==(genuine<=t<signal)
        &&& entry>=signal && genuine<=t<signal ==> ((entry<=t)!=(genuine<=t))
        &&& entry>=decoder && genuine<=t<decoder ==> ((entry<=t)!=(genuine<=t))
    }),
{}
}

verus! {
pub open spec fn wake_seen(wake:Option<nat>,t:nat)->bool {
    wake matches Some(at) && at<=t
}

// Include the worker wake only when the experiment exposes that event.
// A visible unmatched wake continues to distinguish the retained bit after
// the public reads agree. Other observations are carried through unchanged.
pub proof fn response_entry_and_wake<V>(left:V,right:V,a:nat,b:nat,
    real_wake:Option<nat>,cover_wake:nat,visible:bool,t:nat)
    ensures ({
        let genuine_view=(left,a<=t,visible && wake_seen(real_wake,t));
        let cover=(right,b<=t,visible && cover_wake<=t);
        &&& (genuine_view!=cover)==(left!=right || ((a<=t)!=(b<=t))
            || (visible && (wake_seen(real_wake,t)!=(cover_wake<=t))))
        &&& visible && real_wake.is_none() && cover_wake<=t ==> genuine_view!=cover
    }),
{}
}

verus! {
// Once both roles enroll the same labelled wake, stopping may still hide
// one return, and a timestamp retained at that return can outlive the skew.
pub proof fn paired_wake_history<V>(left:V,right:V,a:nat,b:nat,t:nat)
    ensures ({
        let split=(a<=t && t<b) || (b<=t && t<a);
        let past=a!=b && a<=t && b<=t;
        &&& ((left,a<=t)!=(right,b<=t))==(left!=right || split)
        &&& ((left,stamped(a,t))!=(right,stamped(b,t)))==(left!=right || split || past)
        &&& ((left,stamped(a,t))!=(right,stamped(b,t)) &&
             (left,a<=t)==(right,b<=t))==(left==right && past)
    }),
{
    retained_timestamp(a,b,t);
}
}

verus! {
#[derive(PartialEq,Eq)]
pub enum RequestSignal { Waiting, Forwarded, Abandoned }
pub enum WakeStep { Forward, Teardown, Worker(nat) }
pub struct WakeState { pub signal:RequestSignal, pub done:bool, pub stamp:Option<nat> }

// Both roles run the same event up to the decision to enter a continuation.
// A worker step models the wait returning and inspecting the forwarding
// marker. No fairness or upper bound on the next worker step is assumed.
pub open spec fn wake_step(s:WakeState,step:WakeStep,cover:bool)->(WakeState,bool) {
    match step {
        WakeStep::Forward if s.signal==RequestSignal::Waiting =>
            (WakeState{signal:RequestSignal::Forwarded,..s},false),
        WakeStep::Teardown if s.signal==RequestSignal::Waiting =>
            (WakeState{signal:RequestSignal::Abandoned,..s},false),
        WakeStep::Worker(t) if !s.done && s.signal!=RequestSignal::Waiting =>
            (WakeState{signal:s.signal,done:true,
                stamp:if s.signal==RequestSignal::Forwarded {Some(t)} else {None}},
             cover && s.signal==RequestSignal::Forwarded),
        _=>(s,false),
    }
}
pub open spec fn replay_wakes(s:WakeState,steps:Seq<WakeStep>,cover:bool)->WakeState
    decreases steps.len()
{
    if steps.len()==0 {s} else {wake_step(replay_wakes(s,steps.drop_last(),cover),steps.last(),cover).0}
}

pub proof fn common_wake_prefix(s:WakeState,steps:Seq<WakeStep>)
    ensures replay_wakes(s,steps,true)==replay_wakes(s,steps,false),
    decreases steps.len(),
{
    if steps.len()>0 {
        let p=steps.drop_last();
        common_wake_prefix(s,p);
        let before=replay_wakes(s,p,true);
        match steps.last() {
            WakeStep::Forward=>{}, WakeStep::Teardown=>{}, WakeStep::Worker(_)=>{},
        }
        assert(wake_step(before,steps.last(),true).0==wake_step(before,steps.last(),false).0);
    }
}
pub proof fn continuation_at_record(s:WakeState,step:WakeStep,cover:bool)
    requires !s.done ==> s.stamp.is_none(),
    ensures wake_step(s,step,cover).1==(cover && s.stamp.is_none() &&
        wake_step(s,step,cover).0.stamp.is_some()),
{
    match step {WakeStep::Forward=>{},WakeStep::Teardown=>{},WakeStep::Worker(_)=>{}}
}
}

verus! {
pub struct WakeRun {
    pub queue:crate::checkpoint_queue::Queue,pub phase:dispatch::Phase,
    pub cut:nat,pub gate:nat,pub opportunity:Option<dispatch::Opportunity>,
    pub wait_return:Option<nat>,
}
pub open spec fn positive_without_early_wake(r:WakeRun)->bool {
    port::returned_positive(dispatch::view(r.queue,r.phase,r.cut,r.gate,r.opportunity))
        && !crate::receipt_delivery::on_time(r.wait_return,r.cut)
}
pub open spec fn prepared_after_wake(r:WakeRun)->bool {
    r.phase.record.is_some() ==> (r.wait_return.is_some() && r.wait_return.unwrap()<=r.phase.record.unwrap())
}
// Uses a positive completed notification and the labelled wait history up to
// the public cutoff. It reads neither the response plaintext nor a private timestamp.
pub proof fn covered_positive_woke(r:WakeRun)
    requires prepared_after_wake(r),
    ensures !positive_without_early_wake(r),
{
    if port::returned_positive(dispatch::view(r.queue,r.phase,r.cut,r.gate,r.opportunity)) {
        assert(dispatch::bit(r.phase,r.cut));
    }
}

// Original marginals suffice. Real and cover may have different numbers of
// equally weighted rows and need no coupling. For this one test the cover
// acceptance count is zero, hence the advantage is exactly real_yes / n_real.
pub proof fn wake_test_marginals(n_real:nat,n_cover:nat,
    genuine:spec_fn(nat)->WakeRun,cover:spec_fn(nat)->WakeRun)
    requires forall|i:nat| i<n_cover ==> prepared_after_wake(#[trigger] cover(i)),
    ensures release_jitter::line(0,n_cover,|i:nat| positive_without_early_wake(cover(i)))==0,
        release_jitter::line(0,n_real,|i:nat| positive_without_early_wake(genuine(i)))<=n_real,
    decreases n_real+n_cover,
{
    if n_cover>0 {
        let i=(n_cover-1) as nat;
        covered_positive_woke(cover(i));
        wake_test_marginals(n_real,i,genuine,cover);
    } else if n_real>0 {
        wake_test_marginals((n_real-1) as nat,0,genuine,cover);
    }
}
}

verus! {
// Include the public clock sample, syscall outcome, cutoff bit or addressed
// delivery in P whenever the respective observer can see it. Private steps
// can stutter indefinitely, including after writing a complete record.
pub enum PartitionStep<P,W> { Public(P), Worker(W) }
pub open spec fn relay_tape<P,W>(steps:Seq<PartitionStep<P,W>>)->Seq<P>
    decreases steps.len()
{
    if steps.len()==0 {Seq::empty()} else {
        let prefix=relay_tape(steps.drop_last());
        match steps.last() {PartitionStep::Public(p)=>prefix.push(p),PartitionStep::Worker(_)=>prefix}
    }
}
pub open spec fn partition_run<S,H,P,W>(relay:S,worker:H,steps:Seq<PartitionStep<P,W>>,
    public_step:spec_fn(S,P)->S,private_step:spec_fn(H,W)->H)->(S,H)
    decreases steps.len()
{
    if steps.len()==0 {(relay,worker)} else {
        let (s,h)=partition_run(relay,worker,steps.drop_last(),public_step,private_step);
        match steps.last() {
            PartitionStep::Public(p)=>(public_step(s,p),h),
            PartitionStep::Worker(w)=>(s,private_step(h,w)),
        }
    }
}
pub open spec fn relay_run<S,P>(s:S,steps:Seq<P>,step:spec_fn(S,P)->S)->S
    decreases steps.len()
{
    if steps.len()==0 {s} else {step(relay_run(s,steps.drop_last(),step),steps.last())}
}
pub proof fn isolated_relay_prefix<S,H,P,W>(s:S,h:H,steps:Seq<PartitionStep<P,W>>,
    public_step:spec_fn(S,P)->S,private_step:spec_fn(H,W)->H)
    ensures partition_run(s,h,steps,public_step,private_step).0==relay_run(s,relay_tape(steps),public_step),
    decreases steps.len(),
{
    if steps.len()>0 {
        let before=steps.drop_last();
        isolated_relay_prefix(s,h,before,public_step,private_step);
        match steps.last() {
            PartitionStep::Public(p)=>{
                let tape=relay_tape(steps);
                assert(tape.drop_last() =~= relay_tape(before));
                assert(tape.last()==p);
            },
            PartitionStep::Worker(_)=>{},
        }
    }
}
}

verus! {
// Public states may contain a retained history and an adaptive host. The
// private state type, number of worker steps and continuation can differ.
pub proof fn isolated_relay_pair<S,A,B,P,X,Y>(initial:S,a:A,b:B,
    left:Seq<PartitionStep<P,X>>,right:Seq<PartitionStep<P,Y>>,relay:spec_fn(S,P)->S,
    x:spec_fn(A,X)->A,y:spec_fn(B,Y)->B)
    requires relay_tape(left)==relay_tape(right),
    ensures partition_run(initial,a,left,relay,x).0==partition_run(initial,b,right,relay,y).0,
{
    isolated_relay_prefix(initial,a,left,relay,x);
    isolated_relay_prefix(initial,b,right,relay,y);
}
}

verus! {
// A row is one finite stopped execution, including its private initial state.
// Repeated rows represent probability mass. Rows in the two laws need no pairing.
pub type StoppedRows<H,P,W> = spec_fn(nat)->(H,Seq<PartitionStep<P,W>>);

pub open spec fn tape_yes<H,P,W>(n:nat,rows:StoppedRows<H,P,W>,test:spec_fn(Seq<P>)->bool)->nat {
    release_jitter::line(0,n,|i:nat| test(relay_tape(rows(i).1)))
}
pub open spec fn relay_yes<S,H,P,W>(n:nat,initial:S,rows:StoppedRows<H,P,W>,
    relay:spec_fn(S,P)->S,worker:spec_fn(H,W)->H,test:spec_fn(S)->bool)->nat {
    release_jitter::line(0,n,|i:nat| test(partition_run(initial,rows(i).0,rows(i).1,relay,worker).0))
}

proof fn relay_count_projection<S,H,P,W>(n:nat,initial:S,rows:StoppedRows<H,P,W>,
    relay:spec_fn(S,P)->S,worker:spec_fn(H,W)->H,test:spec_fn(S)->bool)
    ensures relay_yes(n,initial,rows,relay,worker,test)
        ==tape_yes(n,rows,|t:Seq<P>| test(relay_run(initial,t,relay))),
    decreases n,
{
    if n>0 {
        let k=(n-1) as nat;
        relay_count_projection(k,initial,rows,relay,worker,test);
        isolated_relay_prefix(initial,rows(k).0,rows(k).1,relay,worker);
    }
}

// If m left and n right equiprobable rows realize the original stopped laws,
// budget/(m*n) bounds every relay test whenever it bounds every public tape test.
pub proof fn isolated_relay_marginals<S,A,B,P,X,Y>(m:nat,n:nat,budget:nat,initial:S,
    left:StoppedRows<A,P,X>,right:StoppedRows<B,P,Y>,relay:spec_fn(S,P)->S,
    x:spec_fn(A,X)->A,y:spec_fn(B,Y)->B,test:spec_fn(S)->bool)
    requires m>0,n>0,
        forall|f:spec_fn(Seq<P>)->bool| #[trigger] tape_yes(m,left,f)*n<=tape_yes(n,right,f)*m+budget
            && tape_yes(n,right,f)*m<=tape_yes(m,left,f)*n+budget,
    ensures relay_yes(m,initial,left,relay,x,test)*n<=relay_yes(n,initial,right,relay,y,test)*m+budget,
        relay_yes(n,initial,right,relay,y,test)*m<=relay_yes(m,initial,left,relay,x,test)*n+budget,
{
    let pullback=|t:Seq<P>| test(relay_run(initial,t,relay));
    relay_count_projection(m,initial,left,relay,x,test);
    relay_count_projection(n,initial,right,relay,y,test);
    assert(tape_yes(m,left,pullback)*n<=tape_yes(n,right,pullback)*m+budget);
}
}

verus! {
// Ordinary post-record retirement. "armed" means the worker reaches its
// retirement read. A retained byte is usable after both write and read
// entry; the remaining kernel, worker and teardown delay may be unbounded.
pub open spec fn retirement_exit(armed:Option<nat>,signal:Option<nat>,tail:Option<nat>)->Option<nat> {
    match (armed,signal,tail) {
        (Some(a),Some(s),Some(d))=>Some((if a>s {a} else {s})+d),
        _=>None,
    }
}
pub open spec fn stopped_exit(exit:Option<nat>,cut:nat)->Option<nat> {
    match exit {Some(t)=>stamped(t,cut),None=>None}
}
pub proof fn early_armed_retirement(a:nat,b:nat,s:nat,tail:Option<nat>,cut:nat)
    requires a<=s && b<=s,
    ensures retirement_exit(Some(a),Some(s),tail)==(match tail {Some(d)=>Some(s+d),None=>None}),
        stopped_exit(retirement_exit(Some(a),Some(s),tail),cut)
        ==stopped_exit(retirement_exit(Some(b),Some(s),tail),cut),
{}

// With a shared finite tail, late entry can leave a permanent difference
// in retained exit timestamps, even after both processes have exited.
pub proof fn late_retirement_history(a:nat,b:nat,s:nat,d:nat,cut:nat)
    ensures ({
        let x=retirement_exit(Some(a),Some(s),Some(d));
        let y=retirement_exit(Some(b),Some(s),Some(d));
        (stopped_exit(x,cut)!=stopped_exit(y,cut)) ==
            (a!=b && (a>s || b>s) && (x.unwrap()<=cut || y.unwrap()<=cut))
    }),
{
    retained_timestamp((if a>s {a} else {s})+d,(if b>s {b} else {s})+d,cut);
}
}

verus! {
pub struct RetirementRow {
    pub armed:Option<nat>,pub signal:Option<nat>,pub tail:Option<nat>,pub cut:nat,
}
pub open spec fn exit_view(r:RetirementRow)->Option<nat> {
    stopped_exit(retirement_exit(r.armed,r.signal,r.tail),r.cut)
}
pub open spec fn signaled_exit_view(r:RetirementRow)->Option<nat> {
    stopped_exit(retirement_exit(r.signal,r.signal,r.tail),r.cut)
}
// Before even an immediately waiting worker could have exited, a late or
// absent wait incurs no charge at this stop.
pub open spec fn exposed_lateness(r:RetirementRow)->bool {
    match (r.signal,r.tail) {
        (Some(s),Some(d))=>s+d<=r.cut && match r.armed {Some(a)=>a>s,None=>true},
        _=>false,
    }
}
pub proof fn retirement_residual(r:RetirementRow)
    ensures (exit_view(r)!=signaled_exit_view(r))==exposed_lateness(r),
{}
pub proof fn retirement_test_count(n:nat,rows:spec_fn(nat)->RetirementRow,test:spec_fn(Option<nat>)->bool)
    ensures ({
        let a=release_jitter::line(0,n,|i:nat| test(exit_view(rows(i))));
        let b=release_jitter::line(0,n,|i:nat| test(signaled_exit_view(rows(i))));
        let e=release_jitter::line(0,n,|i:nat| exposed_lateness(rows(i)));
        a<=b+e && b<=a+e
    })
{
    let a=|i:nat| test(exit_view(rows(i)));
    let b=|i:nat| test(signaled_exit_view(rows(i)));
    let e=|i:nat| exposed_lateness(rows(i));
    assert forall|i:nat| (#[trigger] a(i))!=b(i) implies e(i) by {retirement_residual(rows(i));}
    release_jitter::line_residual(0,n,a,b,e);
}
}

verus! {
pub open spec fn retirement_counts(n:nat,rows:spec_fn(nat)->RetirementRow,
    test:spec_fn(Option<nat>)->bool)->(nat,nat,nat) {
    (release_jitter::line(0,n,|i:nat| test(exit_view(rows(i)))),
     release_jitter::line(0,n,|i:nat| test(signaled_exit_view(rows(i)))),
     release_jitter::line(0,n,|i:nat| exposed_lateness(rows(i))))
}
proof fn retirement_count_transfer(a:nat,b:nat,aa:nat,bb:nat,e:nat,f:nat,m:nat,n:nat,budget:nat)
    requires a<=aa+e,bb<=b+f,aa*n<=bb*m+budget,
    ensures a*n<=b*m+budget+e*n+f*m,
{
    assert(a*n<=aa*n+e*n) by(nonlinear_arith) requires a<=aa+e;
    assert(bb*m<=b*m+f*m) by(nonlinear_arith) requires bb<=b+f;
}
pub proof fn retirement_marginals(m:nat,n:nat,budget:nat,left:spec_fn(nat)->RetirementRow,
    right:spec_fn(nat)->RetirementRow,test:spec_fn(Option<nat>)->bool)
    requires m>0,n>0, ({
        let a=retirement_counts(m,left,test);let b=retirement_counts(n,right,test);
        a.1*n<=b.1*m+budget && b.1*m<=a.1*n+budget
    }),
    ensures ({
        let a=retirement_counts(m,left,test);let b=retirement_counts(n,right,test);
        let bound=budget+a.2*n+b.2*m;
        a.0*n<=b.0*m+bound && b.0*m<=a.0*n+bound
    }),
{
    let a=retirement_counts(m,left,test);let b=retirement_counts(n,right,test);
    retirement_test_count(m,left,test);
    retirement_test_count(n,right,test);
    retirement_count_transfer(a.0,b.0,a.1,b.1,a.2,b.2,m,n,budget);
    retirement_count_transfer(b.0,a.0,b.1,a.1,b.2,a.2,n,m,budget);
}
}

verus! {
// Before public EOF, the ordinary exit alone has zero distinguishing
// advantage, even with unrelated private progress and teardown delays.
pub proof fn before_retirement_signal(r:RetirementRow,eof:nat)
    requires r.cut<eof, match r.signal {Some(s)=>eof<=s,None=>true},
    ensures exit_view(r)==None,
{}
}

verus! {
// A successful one-byte write accepts somewhere between entry and return.
// An already waiting worker can exit before the sender returns.
pub proof fn queued_retirement_bounds(wait:nat,lo:nat,queued:nat,hi:nat,d:nat)
    requires wait<=lo,lo<=queued<=hi,
    ensures ({
        let exit=retirement_exit(Some(wait),Some(queued),Some(d));
        &&& exit==Some(queued+d)
        &&& lo+d<=exit.unwrap()<=hi+d
        &&& retirement_exit(Some(wait),Some(lo),Some(d))==Some(lo+d)
        &&& retirement_exit(Some(wait),Some(hi),Some(d))==Some(hi+d)
    }),
{}

// For two successful writes, this characterizes exactly what their brackets
// alone guarantee about timestamp-bearing observations. Times share an origin.
pub open spec fn same_for_brackets(a:nat,b:nat,c:nat,d:nat,t:nat)->bool {
    forall|x:nat,y:nat| a<=x<=b && c<=y<=d ==> #[trigger] stamped(x,t)==#[trigger] stamped(y,t)
}
pub proof fn retirement_bracket_cut(a:nat,b:nat,c:nat,d:nat,t:nat)
    requires a<=b,c<=d,
    ensures same_for_brackets(a,b,c,d,t)==((a>t && c>t) || (a==b && b==c && c==d)),
{
    if same_for_brackets(a,b,c,d,t) {
        assert(stamped(a,t)==stamped(c,t));
        assert(stamped(a,t)==stamped(d,t));
        assert(stamped(b,t)==stamped(c,t));
    }
}
}

verus! {
// Applies only if the observer can identify entry to this particular
// retirement read. Being blocked on an unspecified operation is weaker.
pub struct ReadAtStart {pub start:nat,pub grant:Option<nat>,pub first_read:Option<nat>}
pub open spec fn read_by_start(r:ReadAtStart)->bool {
    match r.first_read {Some(t)=>t<=r.start,None=>false}
}
pub open spec fn read_requires_grant(r:ReadAtStart)->bool {
    match r.first_read {
        None=>true,
        Some(t)=>match r.grant {Some(g)=>r.start<g && g<=t,None=>false},
    }
}
pub proof fn retirement_read_marginals(m:nat,n:nat,genuine:spec_fn(nat)->ReadAtStart,
    cover:spec_fn(nat)->ReadAtStart)
    requires forall|i:nat| i<m ==> read_by_start(#[trigger] genuine(i)),
        forall|i:nat| i<n ==> read_requires_grant(#[trigger] cover(i)),
    ensures release_jitter::line(0,m,|i:nat| read_by_start(genuine(i)))==m,
        release_jitter::line(0,n,|i:nat| read_by_start(cover(i)))==0,
    decreases m+n,
{
    if m>0 {
        let i=(m-1) as nat;
        assert(read_by_start(genuine(i)));
        retirement_read_marginals(i,n,genuine,cover);
    } else if n>0 {
        let i=(n-1) as nat;
        assert(read_requires_grant(cover(i)));
        retirement_read_marginals(m,i,genuine,cover);
    }
}
}

verus! {
// On the prearmed profiles the same ever-entered predicate holds at every
// cut on or after the public start, irrespective of later progress.
pub proof fn armed_history_after_start(r:ReadAtStart,t:nat)
    requires read_by_start(r),r.start<=t,
    ensures match r.first_read {Some(a)=>a<=t,None=>false},
{}
}

verus! {
// The public reader may consume the signal while inference is still
// running. The owner retains the allocation until it reaches its join
// after flushing the record, and the reader completes.
pub open spec fn threaded_exit(armed:Option<nat>,signal:Option<nat>,reader_delay:Option<nat>,
    owner_join:Option<nat>,exit_delay:Option<nat>)->Option<nat> {
    retirement_exit(owner_join,retirement_exit(armed,signal,reader_delay),exit_delay)
}
pub proof fn prearmed_owner_exit(a:nat,j:nat,s:nat,read_delay:nat,exit_delay:nat)
    requires a<=s,
    ensures threaded_exit(Some(a),Some(s),Some(read_delay),Some(j),Some(exit_delay))
        ==Some((if j>s+read_delay {j} else {s+read_delay})+exit_delay),
        j<=s ==> threaded_exit(Some(a),Some(s),Some(read_delay),Some(j),Some(exit_delay))
            ==Some(s+read_delay+exit_delay),
{}
pub proof fn unfinished_owner(a:Option<nat>,s:Option<nat>,r:Option<nat>,j:Option<nat>,d:Option<nat>)
    requires s.is_none() || j.is_none() || r.is_none() || d.is_none() || a.is_none(),
    ensures threaded_exit(a,s,r,j,d).is_none(),
{}
}

verus! {
// Report elapsed times without assuming either the EOF observation or
// acceptance of the byte coincides with an endpoint of its syscall.
pub proof fn eof_elapsed_bracket(first:nat,eof:nat,last:nat,begin:nat,queued:nat,end:nat)
    requires first<=eof<=last<=begin<=queued<=end,
    ensures begin-last<=queued-eof<=end-first,
{}
}

verus! {
// Fixed opportunity on a public monotonic clock. The actual opportunity
// may be late or permanently unavailable. It does not require a private join.
pub open spec fn hard_cleanup(eof:nat,received:nat,late:Option<nat>)->Option<nat> {
    let target=eof+100_000_000nat;
    match late {Some(d)=>Some((if received>target {received} else {target})+d),None=>None}
}
pub proof fn hard_cleanup_opportunity(eof:nat,received:nat,late:nat)
    ensures ({
        let issue=hard_cleanup(eof,received,Some(late)).unwrap();
        &&& issue>=eof+100_000_000nat && issue>=received
        &&& received<=eof+100_000_000nat ==> issue==eof+100_000_000nat+late
    }),
{}

// Only an acceptance that is already in the host's stopped history is
// released to the simulator. Dispatch, an outstanding syscall and exit
// are separate events; none synthesizes an observed acceptance.
pub enum CleanupObservation { Eof(nat), Issue(nat), Accepted(nat), Exit(nat), Other(nat) }
pub open spec fn accepted_commands(history:Seq<CleanupObservation>)->Seq<nat>
    decreases history.len()
{
    if history.len()==0 { Seq::empty() } else {
        let seen=accepted_commands(history.drop_last());
        match history.last() {CleanupObservation::Accepted(t)=>seen.push(t),_=>seen}
    }
}
pub proof fn observed_command_step(history:Seq<CleanupObservation>,event:CleanupObservation)
    ensures accepted_commands(history.push(event))==match event {
        CleanupObservation::Accepted(t)=>accepted_commands(history).push(t),_=>accepted_commands(history)},
{
    assert(history.push(event).drop_last() =~= history);
}

// Every test of the host plus simulator command history has an exact
// host-only test, including when the host chose the stop adaptively.
pub proof fn public_command_count(n:nat,rows:spec_fn(nat)->Seq<CleanupObservation>,
    test:spec_fn(Seq<CleanupObservation>,Seq<nat>)->bool,
    host_test:spec_fn(Seq<CleanupObservation>)->bool)
    requires forall|h:Seq<CleanupObservation>| #[trigger] host_test(h)==test(h,accepted_commands(h)),
    ensures release_jitter::line(0,n,|i:nat| host_test(rows(i)))
        ==release_jitter::line(0,n,|i:nat| test(rows(i),accepted_commands(rows(i)))),
    decreases n,
{
    if n>0 {
        let k=(n-1) as nat;
        public_command_count(k,rows,test,host_test);
        assert(host_test(rows(k))==test(rows(k),accepted_commands(rows(k))));
    }
}
}

verus! {
// Equal public acceptance histories cannot determine the stopped exit
// observation. The accepted signal can have different downstream delays.
pub proof fn hard_exit_residual(accepted:nat,left:nat,right:nat,cut:nat)
    ensures ((stamped(accepted,cut),stamped(left,cut))!=(stamped(accepted,cut),stamped(right,cut)))
        ==(left!=right && (left<=cut || right<=cut)),
{
    retained_timestamp(left,right,cut);
}
}

verus! {
pub proof fn cleanup_requested_step(h:Seq<CleanupObservation>,e:CleanupObservation)
    ensures (accepted_commands(h.push(e)).len()>0)
        ==(accepted_commands(h).len()>0 || match e {CleanupObservation::Accepted(_)=>true,_=>false}),
{
    observed_command_step(h,e);
}
pub proof fn command_pullback(n:nat,rows:spec_fn(nat)->Seq<CleanupObservation>,
    test:spec_fn(Seq<CleanupObservation>,Seq<nat>)->bool)
    ensures ({
        let host_test=|h:Seq<CleanupObservation>| test(h,accepted_commands(h));
        release_jitter::line(0,n,|i:nat| host_test(rows(i)))
            ==release_jitter::line(0,n,|i:nat| test(rows(i),accepted_commands(rows(i))))
    }),
{
    let host_test=|h:Seq<CleanupObservation>| test(h,accepted_commands(h));
    public_command_count(n,rows,test,host_test);
}
}

verus! {
// Either successful-return observer may run first. Both follow the
// kernel action. No ordering between tracer delivery and the caller's
// post-call clock is required.
pub proof fn cleanup_acceptance_interval(target:nat,pre:nat,action:nat,caller:nat,host:nat)
    requires target<=pre<=action<=caller,action<=host,
    ensures pre-target<=action-target<=(if caller<host {caller} else {host})-target,
{}
}

verus! {
// Grant times are elapsed since each final request-send return. These
// bounds concern the bit "grant already accepted" at the chosen stop.
pub proof fn granted_at_stop(a0:nat,a:nat,a1:nat,b0:nat,b:nat,b1:nat,t:nat)
    requires a0<=a<=a1,b0<=b<=b1,
    ensures ({
        &&& (t<a0 && t<b0 || a1<=t && b1<=t) ==> ((a<=t)==(b<=t))
        &&& (a1<=t && t<b0 || b1<=t && t<a0) ==> ((a<=t)!=(b<=t))
    }),
{}
}

verus! {
// Coupled stopped runs, with arbitrary other public history H. The
// forwarding phase is observable in each history, including pending I/O.
// The order premise is for an enrolled relay that only enters the next
// response read after the grant write succeeds.
pub struct GrantPrefix<H> {
    pub host:H,pub request_sent:bool,pub grant:bool,pub response_read_entered:bool,
}
pub open spec fn grant_order<H>(x:GrantPrefix<H>)->bool {
    (x.grant ==> x.request_sent) && (x.response_read_entered ==> x.grant)
}
pub open spec fn grant_public<H>(x:GrantPrefix<H>)->(H,bool,bool) {
    (x.host,x.request_sent,x.response_read_entered)
}
pub open spec fn grant_unresolved<H>(x:GrantPrefix<H>,y:GrantPrefix<H>)->bool {
    grant_public(x)!=grant_public(y) || (x.request_sent && !x.response_read_entered)
}
pub proof fn grant_stopped_test<H>(count:nat,left:spec_fn(nat)->GrantPrefix<H>,
    right:spec_fn(nat)->GrantPrefix<H>,test:spec_fn((H,bool,bool),bool)->bool)
    requires forall|i:nat| grant_order(#[trigger] left(i)) && grant_order(#[trigger] right(i)),
    ensures ({
        let a=release_jitter::line(0,count,|i:nat| test(grant_public(left(i)),left(i).grant));
        let b=release_jitter::line(0,count,|i:nat| test(grant_public(right(i)),right(i).grant));
        let e=release_jitter::line(0,count,|i:nat| grant_unresolved(left(i),right(i)));
        a<=b+e && b<=a+e
    }),
{
    let a=|i:nat| test(grant_public(left(i)),left(i).grant);
    let b=|i:nat| test(grant_public(right(i)),right(i).grant);
    let e=|i:nat| grant_unresolved(left(i),right(i));
    assert forall|i:nat| (#[trigger] a(i))!=b(i) implies e(i) by {
        assert(grant_order(left(i)) && grant_order(right(i)));
    }
    release_jitter::line_residual(0,count,a,b,e);
}
}

verus! {
// Precisely when the phase history suffices to reconstruct the grant bit.
// Includes stopped and failed prefixes. In the middle phase both values
// satisfy the order contract with identical public history.
pub proof fn grant_phase_determines_bit<H>(x:GrantPrefix<H>)
    requires grant_order(x),
    ensures (forall|y:GrantPrefix<H>| grant_order(y) && #[trigger] grant_public(y)==grant_public(x)
             ==> y.grant==x.grant) == (!x.request_sent || x.response_read_entered),
{
    if x.request_sent && !x.response_read_entered {
        let other=GrantPrefix {host:x.host,request_sent:true,grant:!x.grant,response_read_entered:false};
        assert(grant_public(other)==grant_public(x));
        assert(grant_order(other));
    }
}
}

verus! {
// The kernel's final successful send return and the grant acceptance
// can each occur anywhere inside their respective clock brackets.
// Characterize the signed difference of elapsed times across two runs.
pub proof fn grant_elapsed_skew(s0:int,s:int,s1:int,g0:int,g:int,g1:int,
                                t0:int,t:int,t1:int,h0:int,h:int,h1:int)
    requires s0<=s<=s1<=g0<=g<=g1,t0<=t<=t1<=h0<=h<=h1,
    ensures (g0-s1)-(h1-t0)<=(g-s)-(h-t)<=(g1-s0)-(h0-t1),
{}
}

verus! {
// Keep the original read and wake bits in the host view. With a grant-first
// callback, either of these observed events certifies grant acceptance.
pub open spec fn grant_first_prefix<H>(x:GrantPrefix<H>,woke:bool)->GrantPrefix<(H,bool,bool)> {
    GrantPrefix { host:(x.host,x.response_read_entered,woke),request_sent:x.request_sent,
        grant:x.grant,response_read_entered:x.response_read_entered || woke }
}
pub proof fn grant_first_cut<H>(x:GrantPrefix<H>,woke:bool)
    requires grant_order(x),woke ==> x.grant,
    ensures ({
        let p=grant_first_prefix(x,woke);
        &&& grant_order(p)
        &&& (!x.request_sent || x.response_read_entered || woke)
            == (forall|y:GrantPrefix<(H,bool,bool)>| grant_order(y) && #[trigger] grant_public(y)==grant_public(p)
                ==> y.grant==x.grant)
    }),
{
    grant_phase_determines_bit(grant_first_prefix(x,woke));
}
}

verus! {
// The host can choose again after delay. History H includes its observed
// outcomes and previous choices. A shared random tape allows randomized
// policies; no particular distribution on grant, delay or stop is needed.
pub enum GrantChoice { Grant, Delay(nat), Stop }
pub enum PublicGrantEvent {
    Action(GrantChoice,nat), Accepted(nat), WriteError(int,nat), ShortWrite(nat), Other,
}
pub open spec fn grant_outcomes(h:Seq<PublicGrantEvent>)->Seq<PublicGrantEvent>
    decreases h.len()
{
    if h.len()==0 { Seq::empty() } else {
        let prefix=grant_outcomes(h.drop_last());
        match h.last() {PublicGrantEvent::Other=>prefix,e=>prefix.push(e)}
    }
}
pub proof fn public_grant_step(h:Seq<PublicGrantEvent>,e:PublicGrantEvent)
    ensures grant_outcomes(h.push(e))==match e {PublicGrantEvent::Other=>grant_outcomes(h),
                                               _=>grant_outcomes(h).push(e)},
{
    assert(h.push(e).drop_last() =~= h);
}
pub proof fn host_grant_choice<H,R>(a:H,b:H,r:R,policy:spec_fn(H,R)->GrantChoice)
    ensures ((a,policy(a,r))!=(b,policy(b,r)))==(a!=b),
{}
pub proof fn stopped_public_grants(n:nat,rows:spec_fn(nat)->Seq<PublicGrantEvent>,
    test:spec_fn(Seq<PublicGrantEvent>,Seq<PublicGrantEvent>)->bool)
    ensures ({
        let host_only=|h:Seq<PublicGrantEvent>| test(h,grant_outcomes(h));
        release_jitter::line(0,n,|i:nat| host_only(rows(i)))==
        release_jitter::line(0,n,|i:nat| test(rows(i),grant_outcomes(rows(i))))
    }),
{
    let host_only=|h:Seq<PublicGrantEvent>| test(h,grant_outcomes(h));
    assert((|i:nat| host_only(rows(i))) =~= (|i:nat| test(rows(i),grant_outcomes(rows(i)))));
}
}

verus! {
// A view contains the commands actually taken and their observed effects.
// Capture the host's random tape in policy. The environment's row can
// include elapsed time, a pending syscall, failure or an actual worker wake.
pub type GrantHistory<E> = Seq<(GrantChoice,Seq<E>)>;
pub type GrantPolicy<E> = spec_fn(GrantHistory<E>)->GrantChoice;
pub type GrantEffects<E> = spec_fn(GrantHistory<E>,GrantChoice)->Seq<E>;
pub open spec fn host_grant_run<E>(h:GrantHistory<E>,fuel:nat,p:GrantPolicy<E>,env:GrantEffects<E>)
    ->GrantHistory<E> decreases fuel
{
    if fuel==0 {h} else {
        let a=p(h);
        match a {
            GrantChoice::Stop=>h.push((a,env(h,a))),
            GrantChoice::Grant=>h.push((a,env(h,a))),
            GrantChoice::Delay(_)=>host_grant_run(h.push((a,env(h,a))),(fuel-1) as nat,p,env),
        }
    }
}
// Only inspect effects of the selected action on histories reached in
// common. There is no premise about effects of any unchosen action.
pub open spec fn reached_grant_difference<E>(h:GrantHistory<E>,fuel:nat,p:GrantPolicy<E>,
    left:GrantEffects<E>,right:GrantEffects<E>)->bool decreases fuel
{
    if fuel==0 {false} else {
        let a=p(h);
        match a {
            GrantChoice::Stop=>left(h,a)!=right(h,a),
            GrantChoice::Grant=>left(h,a)!=right(h,a),
            GrantChoice::Delay(_)=>left(h,a)!=right(h,a) ||
                reached_grant_difference(h.push((a,left(h,a))),(fuel-1) as nat,p,left,right),
        }
    }
}
pub proof fn grant_run_prefix<E>(h:GrantHistory<E>,n:nat,p:GrantPolicy<E>,env:GrantEffects<E>)
    ensures h.is_prefix_of(host_grant_run(h,n,p,env)), decreases n
{
    if n>0 {
        let a=p(h);
        let row=(a,env(h,a));
        let next=h.push(row);
        if let GrantChoice::Delay(_)=a {
            grant_run_prefix(next,(n-1) as nat,p,env);
        }
    }
}
pub proof fn grant_policy_residual<E>(h:GrantHistory<E>,n:nat,p:GrantPolicy<E>,
    left:GrantEffects<E>,right:GrantEffects<E>)
    ensures (host_grant_run(h,n,p,left)!=host_grant_run(h,n,p,right))
        ==reached_grant_difference(h,n,p,left,right), decreases n
{
    if n>0 {
        let a=p(h);
        let x=h.push((a,left(h,a)));
        let y=h.push((a,right(h,a)));
        let last=h.len() as int;
        assert(x[last]==(a,left(h,a)));
        assert(y[last]==(a,right(h,a)));
        assert((x==y)==(left(h,a)==right(h,a)));
        if let GrantChoice::Delay(_)=a {
            let k=(n-1) as nat;
            if x==y {
                grant_policy_residual(x,k,p,left,right);
            } else {
                grant_run_prefix(x,k,p,left);
                grant_run_prefix(y,k,p,right);
                assert(host_grant_run(x,k,p,left)[last]==x[last]);
                assert(host_grant_run(y,k,p,right)[last]==y[last]);
                assert(host_grant_run(x,k,p,left)!=host_grant_run(y,k,p,right));
            }
        }
    }
}
}

verus! {
// Each row may have a different host tape, stop horizon, and pair of
// physical environments. Both members of a row use the same policy.
pub proof fn host_grant_advantage<E>(count:nat,fuel:spec_fn(nat)->nat,
    policy:spec_fn(nat)->GrantPolicy<E>,left:spec_fn(nat)->GrantEffects<E>,
    right:spec_fn(nat)->GrantEffects<E>,test:spec_fn(GrantHistory<E>)->bool)
    ensures ({
        let h=Seq::empty();
        let a=release_jitter::line(0,count,|i:nat| test(host_grant_run(h,fuel(i),policy(i),left(i))));
        let b=release_jitter::line(0,count,|i:nat| test(host_grant_run(h,fuel(i),policy(i),right(i))));
        let e=release_jitter::line(0,count,|i:nat| reached_grant_difference(h,fuel(i),policy(i),left(i),right(i)));
        a<=b+e && b<=a+e
    })
{
    let h=Seq::empty();
    let a=|i:nat| test(host_grant_run(h,fuel(i),policy(i),left(i)));
    let b=|i:nat| test(host_grant_run(h,fuel(i),policy(i),right(i)));
    let e=|i:nat| reached_grant_difference(h,fuel(i),policy(i),left(i),right(i));
    assert forall|i:nat| (#[trigger] a(i))!=b(i) implies e(i) by {
        grant_policy_residual(h,fuel(i),policy(i),left(i),right(i));
    }
    release_jitter::line_residual(0,count,a,b,e);
}
}
