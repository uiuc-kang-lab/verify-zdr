//! Construct the real, completed packet trace from reached monitored reports.
use vstd::prelude::*;
use crate::{composition::Transport,effects::{self,Hash},finite_oracle::{self as dist,Law},
    packet_game::Export,receipt_attempts::{first,first_bound,origin,stable_origin,Attempt},
    receipt_channel_hybrid::{self as wire,Bytes,Cut,Miss,Network,Packets,Sample,Trace,Wire},
    receipt_experiment::{self as app,Source},receipt_public_law::{self as public,Real},
    transcript::{self,History,Lane,Schedule,Streams}};

verus! {

pub open spec fn fields<T:Transport,D:Hash>(a:Attempt<T>)->Packets {
    let x=a.input();
    Packets {
        request:if x.leak.request {Some(x.request)} else {None},
        receipt:if x.leak.receipt {Some((Export::Receipt{received:x.received}).observed::<D>())} else {None},
    }
}

/// Bind the full attempted frames to the checked client report, even when
/// the actual socket writes only a prefix of the last attempted frame.
pub proof fn attempted_frames<T:Transport,D:Hash>(a:Attempt<T>,digest:spec_fn(Bytes)->[u8;32])
    requires a.valid::<D>(digest),
    ensures match a {
        Attempt::Stopped=>fields::<T,D>(a).request is None && fields::<T,D>(a).receipt is None,
        Attempt::Established {report:r,context:_}=>{
            let p=fields::<T,D>(a);
            &&& (p.request is Some) == (r.events.len()>=1)
            &&& p.request is Some ==> (Export::Record{ciphertext:p.request.unwrap()}).observed::<D>()
                == effects::frame(r.events[0].bytes())
            &&& (p.receipt is Some) == (r.events.len()==2)
            &&& p.receipt is Some ==> p.receipt.unwrap()==effects::frame(r.events[1].bytes())
        }
    },
{}

pub open spec fn append(trace:Trace,l:Lane,p:Packets)->Trace {
    let sent=match p.request {Some(raw)=>trace.push(Wire::Request(l,raw)),None=>trace};
    match p.receipt {Some(frame)=>sent.push(Wire::Receipt(l,frame)),None=>sent}
}

pub open spec fn collected<T:Transport,D:Hash>(s:Source<T>,h:History)->Trace decreases h.len() {
    if h.len()==0 {Seq::empty()} else {
        let prev=h.drop_last();
        let lane=h.last().poll.lane;
        let trace=collected::<T,D>(s,prev);
        if first(prev,lane)==prev.len() {append(trace,lane,fields::<T,D>(app::actual(s,prev,lane)))}
        else {trace}
    }
}

pub proof fn trace_budget<T:Transport,D:Hash>(s:Source<T>,h:History)
    ensures collected::<T,D>(s,h).len()<=2*h.len(),
    decreases h.len(),
{
    if h.len()>0 {
        let prev=h.drop_last();
        trace_budget::<T,D>(s,prev);
        let lane=h.last().poll.lane;
        let trace=collected::<T,D>(s,prev);
        let p=fields::<T,D>(app::actual(s,prev,lane));
        assert(append(trace,lane,p).len()<=trace.len()+2);
    }
}

proof fn append_readout(trace:Trace,l:Lane,p:Packets,k:Lane)
    ensures ({
        let was=wire::packets(trace,k);let now=wire::packets(append(trace,l,p),k);
        &&& now.request==if k==l && was.request is None {p.request} else {was.request}
        &&& now.receipt==if k==l && was.receipt is None {p.receipt} else {was.receipt}
    }),
{
    let sent=match p.request {
        Some(raw)=>{assert(trace.push(Wire::Request(l,raw)).drop_last() =~= trace); trace.push(Wire::Request(l,raw))},
        None=>trace,
    };
    let was=wire::packets(trace,k);
    assert(wire::packets(sent,k).request==if l==k && was.request is None {p.request} else {was.request});
    assert(wire::packets(sent,k).receipt==was.receipt);
    if let Some(frame)=p.receipt {
        assert(sent.push(Wire::Receipt(l,frame)).drop_last() =~= sent);
        assert(append(trace,l,p)==sent.push(Wire::Receipt(l,frame)));
    } else {assert(append(trace,l,p)==sent);}
    reveal_with_fuel(wire::packets,3);
}

pub proof fn recorded<T:Transport,D:Hash>(s:Source<T>,h:History,l:Lane)
    ensures wire::packets(collected::<T,D>(s,h),l)==if first(h,l)<h.len()
        {fields::<T,D>(app::actual(s,h,l))} else {Packets{request:None,receipt:None}},
    decreases h.len(),
{
    if h.len()>0 {
        let prev=h.drop_last();
        let step=h.last();let k=step.poll.lane;
        recorded::<T,D>(s,prev,l);
        assert(prev.push(step) =~= h);
        first_bound(prev,l);first_bound(prev,k);
        if first(prev,l)<prev.len() || k==l {stable_origin(prev,step,l);}
        if first(prev,k)==prev.len() {
            append_readout(collected::<T,D>(s,prev),k,fields::<T,D>(app::actual(s,prev,k)),l);
        }
    }
}

proof fn prefix(streams:Streams,f:Schedule,h:History,n:nat)
    ensures ({let last=transcript::run(streams,f,h,n);h.len()<=last.len() && last.take(h.len() as int)==h}),
    decreases n,
{
    if n>0 && f(h) is Some {
        let p=f(h).unwrap();let next=h.push(transcript::next(h,p,streams(h,p.lane)));
        prefix(streams,f,next,(n-1) as nat);
        assert(transcript::run(streams,f,next,(n-1) as nat).take(h.len() as int) =~= h);
    } else {assert(h.take(h.len() as int) =~= h);}
}

proof fn retain(h:History,last:History,l:Lane)
    requires h.len()<=last.len(),last.take(h.len() as int)==h,first(h,l)<h.len(),
    ensures first(last,l)<last.len(),origin(last,l)==origin(h,l),
    decreases last.len()-h.len(),
{
    if last.len()==h.len() {assert(last =~= h);}
    else {
        let prev=last.drop_last();
        assert(prev.take(h.len() as int) =~= h);
        retain(h,prev,l);
        stable_origin(prev,last.last(),l);
        assert(prev.push(last.last()) =~= last);
    }
}

/// For the actual source's reached attempts, all packet fields are derived.
/// The only first local discrepancy that can remain is the public cut policy.
pub proof fn only_cut<T:Transport,D:Hash,A>(s:Source<T>,aux:A,cut:Cut<A>,f:Schedule,h:History,n:nat)
    ensures ({
        let end=transcript::run(app::real_stream(s),f,h,n);
        let sample=Sample{source:s,network:(aux,collected::<T,D>(s,end))};
        let bad=wire::first::<T,D,A>(sample,cut,f,h,n);
        bad is None || bad==Some(Miss::Cut)
    }),
    decreases n,
{
    if n>0 {
        if let Some(p)=f(h) {
            let a=app::actual(s,h,p.lane);
            let step=transcript::next(h,p,a.writes());
            let next=h.push(step);
            let end=transcript::run(app::real_stream(s),f,next,(n-1) as nat);
            let sample=Sample{source:s,network:(aux,collected::<T,D>(s,end))};
            prefix(app::real_stream(s),f,next,(n-1) as nat);
            first_bound(h,p.lane);stable_origin(h,step,p.lane);
            assert(next.drop_last() =~= h);
            assert(first(next,p.lane)<next.len());
            retain(next,end,p.lane);recorded::<T,D>(s,end,p.lane);
            assert(wire::packets(sample.network.1,p.lane)==fields::<T,D>(a));
            let x=a.input();
            crate::receipt_demand::digest_threshold(x,transcript::consumed(h,p.lane),p.limit);
            assert(wire::mismatch::<T,D,A>(sample,cut,h,p) is None ||
                wire::mismatch::<T,D,A>(sample,cut,h,p)==Some(Miss::Cut));
            only_cut::<T,D,A>(s,aux,cut,f,next,(n-1) as nat);
        }
    }
}

pub open spec fn samples<T:Transport,D:Hash,A>(xs:Law<Real<T,A>>,sched:spec_fn(A)->Schedule,n:nat)
    ->Law<Sample<T,A>> decreases xs.len(),
{
    if xs.len()==0 {Seq::empty()} else {
        let ((aux,s),w)=xs.last();
        let h=transcript::run(app::real_stream(s),sched(aux),Seq::empty(),n);
        samples::<T,D,A>(xs.drop_last(),sched,n).push((Sample{source:s,network:(aux,collected::<T,D>(s,h))},w))
    }
}

pub open spec fn reached<T:Transport,D:Hash,A>(xs:Law<Real<T,A>>,f:spec_fn(A)->Schedule,n:nat,
    digest:spec_fn(Bytes)->[u8;32])->bool {
    forall|i:int| 0<=i<xs.len() && xs[i].1>0 ==> #[trigger]
        app::admissible::<T,D>(xs[i].0.1,f(xs[i].0.0),Seq::empty(),n,digest)
}

pub proof fn real_counts<T:Transport,D:Hash,A>(xs:Law<Real<T,A>>,cut:Cut<A>,f:spec_fn(A)->Schedule,
    o:spec_fn(A,History)->bool,n:nat,digest:spec_fn(Bytes)->[u8;32])
    requires reached::<T,D,A>(xs,f,n,digest),
    ensures ({
        let rows=samples::<T,D,A>(xs,f,n);let c=wire::counts::<T,D,A>(rows,cut,f,o,n);
        &&& rows.len()==xs.len() && dist::weight(rows)==dist::weight(xs)
        &&& wire::ready::<T,D,A>(rows,f,n,digest)
        &&& c.requests==0 && c.receipts==0
        &&& c.source==dist::expectation(xs,public::source_test(f,o,n))
    }),
    decreases xs.len(),
{
    if xs.len()>0 {
        let prev=xs.drop_last();let ((aux,s),w)=xs.last();
        let earlier=samples::<T,D,A>(prev,f,n);
        let rows=samples::<T,D,A>(xs,f,n);
        assert forall|i:int| 0<=i<prev.len() && prev[i].1>0 implies #[trigger]
            app::admissible::<T,D>(prev[i].0.1,f(prev[i].0.0),Seq::empty(),n,digest)
            by {assert(prev[i]==xs[i]);}
        real_counts::<T,D,A>(prev,cut,f,o,n,digest);
        assert(rows.drop_last() =~= earlier);
        assert forall|i:int| 0<=i<rows.len() && rows[i].1>0 implies #[trigger]
            app::admissible::<T,D>(rows[i].0.source,f(rows[i].0.network.0),Seq::empty(),n,digest) by {
            if i<earlier.len() {assert(rows[i]==earlier[i]);}
            else {assert(rows[i]==rows.last() && xs[i]==xs.last());}
        }
        only_cut::<T,D,A>(s,aux,cut,f(aux),Seq::empty(),n);
    }
}

pub proof fn application_bound<T:Transport,D:Hash,A>(left:Law<Real<T,A>>,right:Law<Real<T,A>>,
    channel0:Law<Network<A>>,channel1:Law<Network<A>>,cut:Cut<A>,f:spec_fn(A)->Schedule,
    o:spec_fn(A,History)->bool,n:nat,digest:spec_fn(Bytes)->[u8;32],epsilon:nat)
    requires reached::<T,D,A>(left,f,n,digest),reached::<T,D,A>(right,f,n,digest),
        dist::weight(left)==dist::weight(right),dist::weight(channel0)==dist::weight(left),
        dist::weight(channel1)==dist::weight(right),
        ({
            let w=dist::weight(left);let test=wire::public_test(cut,f,o,n);
            let p=wire::wins(channel0,test);let q=wire::wins(channel1,test);
            wire::guess(p,q,w)<=w+epsilon && wire::guess(q,p,w)<=w+epsilon
        }),
    ensures ({
        let w=dist::weight(left);
        let l=samples::<T,D,A>(left,f,n);let r=samples::<T,D,A>(right,f,n);
        let lc=wire::counts::<T,D,A>(l,cut,f,o,n).cuts;let rc=wire::counts::<T,D,A>(r,cut,f,o,n).cuts;
        let test=public::source_test(f,o,n);
        wire::gap(dist::expectation(left,test)*w,dist::expectation(right,test)*w)
            <= (epsilon+lc+rc)*w +
                wire::variation(wire::public_law(l),channel0)+wire::variation(wire::public_law(r),channel1)
    }),
{
    real_counts::<T,D,A>(left,cut,f,o,n,digest);
    real_counts::<T,D,A>(right,cut,f,o,n,digest);
    wire::channel_advantage::<T,D,A>(samples::<T,D,A>(left,f,n),samples::<T,D,A>(right,f,n),
        channel0,channel1,cut,f,o,n,digest,epsilon);
}

// Public values delivered to one driver by the two selected CryptoVerif
// channels. The driver records which invocation it scheduled on each lane.
pub enum Release {
    InitSend {lane:Lane, counter:[u8;8], ciphertext:Bytes, frame:Bytes},
    ClientReceipt {lane:Lane, frame:Bytes},
}
pub type DriverView<A> = (A, Seq<Release>);

pub open spec fn readouts(outputs:Seq<Release>)->Trace decreases outputs.len() {
    if outputs.len()==0 {Seq::empty()} else {
        let prefix=readouts(outputs.drop_last());
        prefix.push(match outputs.last() {
            Release::InitSend {lane,counter:_,ciphertext,frame:_}=>Wire::Request(lane,ciphertext),
            Release::ClientReceipt {lane,frame}=>Wire::Receipt(lane,frame),
        })
    }
}

/// Ordered, one-for-one public field projection, for every prefix. The raw
/// ciphertext feeds the application's own framing; the receipt is already framed.
pub proof fn released_fields(outputs:Seq<Release>,lane:Lane,counter:[u8;8],ciphertext:Bytes,frame:Bytes)
    ensures
        readouts(outputs.push(Release::InitSend{lane,counter,ciphertext,frame}))
            ==readouts(outputs).push(Wire::Request(lane,ciphertext)),
        readouts(outputs.push(Release::ClientReceipt{lane,frame}))
            ==readouts(outputs).push(Wire::Receipt(lane,frame)),
{
    assert(outputs.push(Release::InitSend{lane,counter,ciphertext,frame}).drop_last() =~= outputs);
    assert(outputs.push(Release::ClientReceipt{lane,frame}).drop_last() =~= outputs);
}

pub open spec fn driver_test<A>(cut:Cut<A>,f:spec_fn(A)->Schedule,o:spec_fn(A,History)->bool,n:nat)
    ->spec_fn(DriverView<A>)->bool {
    |v:DriverView<A>| wire::public_test(cut,f,o,n)((v.0,readouts(v.1)))
}

/// The source arms construct their own traces from reached monitored reports.
/// Each deployment-to-game gap is charged only on this particular test. The
/// two guesses refer to identical public driver code, with opposite final bits.
pub proof fn application_test_bound<T:Transport,D:Hash,A>(
    left:Law<Real<T,A>>,right:Law<Real<T,A>>,game0:Law<DriverView<A>>,game1:Law<DriverView<A>>,
    cut:Cut<A>,f:spec_fn(A)->Schedule,o:spec_fn(A,History)->bool,n:nat,
    digest:spec_fn(Bytes)->[u8;32],epsilon:nat)
    requires reached::<T,D,A>(left,f,n,digest),reached::<T,D,A>(right,f,n,digest),
        dist::weight(left)==dist::weight(right),dist::weight(game0)==dist::weight(left),
        dist::weight(game1)==dist::weight(right),
        ({
            let w=dist::weight(left);let test=driver_test(cut,f,o,n);
            let p=wire::wins(game0,test);let q=wire::wins(game1,test);
            let correct=wire::guess(p,q,w);let wrong=wire::guess(q,p,w);
            correct<=wrong+2*epsilon && wrong<=correct+2*epsilon
        }),
    ensures ({
        let l=samples::<T,D,A>(left,f,n);let r=samples::<T,D,A>(right,f,n);
        let lc=wire::counts::<T,D,A>(l,cut,f,o,n).cuts;let rc=wire::counts::<T,D,A>(r,cut,f,o,n).cuts;
        let packet=wire::public_test(cut,f,o,n);let game=driver_test(cut,f,o,n);
        let gap0=wire::gap(wire::wins(wire::public_law(l),packet),wire::wins(game0,game));
        let gap1=wire::gap(wire::wins(wire::public_law(r),packet),wire::wins(game1,game));
        let source=public::source_test(f,o,n);
        wire::gap(dist::expectation(left,source),dist::expectation(right,source))
            <= lc+rc+gap0+epsilon+gap1
    }),
{
    let l=samples::<T,D,A>(left,f,n);let r=samples::<T,D,A>(right,f,n);
    real_counts::<T,D,A>(left,cut,f,o,n,digest);
    real_counts::<T,D,A>(right,cut,f,o,n,digest);
    wire::local_bound::<T,D,A>(l,cut,f,o,n,digest);
    wire::local_bound::<T,D,A>(r,cut,f,o,n,digest);
    let test=driver_test(cut,f,o,n);
    wire::wins_bound(game0,test);wire::wins_bound(game1,test);
    let p=wire::wins(game0,test);let q=wire::wins(game1,test);
    assert(p<=q+epsilon && q<=p+epsilon);
}

// The observer reads one ciphertext byte on lane 0. A second lane makes the
// full tables disjoint even though this observer accepts one draw in each.
pub open spec fn two_lanes(visible:u8,other:u8)->Network<()> {
    ((),seq![Wire::Request((0,false),seq![visible]),Wire::Request((1,false),seq![other])])
}
pub open spec fn probe_cut()->Cut<()> {
    |_:(),_:History,_:Lane,_:Packets| crate::receipt_gate::Leakage {request:true,receipt:false,written:5}
}
pub open spec fn probe_schedule()->spec_fn(())->Schedule {
    |_:()| |_:History| Some(transcript::Poll{lane:(0,false),limit:5})
}
pub open spec fn probe_observer()->spec_fn((),History)->bool {
    |_:(),h:History| h.len()==1 && h[0].bytes.len()==5 && h[0].bytes[4]==1
}

proof fn probe_byte(v:u8,h:u8)
    ensures wire::public_test(probe_cut(),probe_schedule(),probe_observer(),1)(two_lanes(v,h))==(v==1),
{
    let net=two_lanes(v,h);
    let before=seq![Wire::Request((0nat,false),seq![v])];
    assert(net.1.drop_last() =~= before);
    assert(before.drop_last() =~= Seq::empty());
    reveal_with_fuel(wire::packets,3);
    let empty=Seq::empty();
    let poll=transcript::Poll{lane:(0,false),limit:5};
    assert(wire::wire_step(net,probe_cut(),empty,poll).bytes =~= effects::frame(seq![v]));
    reveal_with_fuel(wire::replay,2);
}

pub proof fn separated_packet_tables()
    ensures ({
        let a=seq![(two_lanes(0,12),1nat),(two_lanes(1,12),1nat)];
        let b=seq![(two_lanes(0,34),1nat),(two_lanes(1,34),1nat)];
        let test=wire::public_test(probe_cut(),probe_schedule(),probe_observer(),1);
        &&& dist::weight(a)==2 && dist::weight(b)==2
        &&& wire::wins(a,test)==1 && wire::wins(b,test)==1
        &&& wire::variation(a,b)==4
    }),
{
    let a0=two_lanes(0,12);let a1=two_lanes(1,12);
    let b0=two_lanes(0,34);let b1=two_lanes(1,34);
    let a=seq![(a0,1nat),(a1,1nat)];let b=seq![(b0,1nat),(b1,1nat)];
    assert(a.drop_last() =~= seq![(a0,1nat)]);assert(b.drop_last() =~= seq![(b0,1nat)]);
    assert(a.drop_last().drop_last() =~= Seq::empty());
    assert(b.drop_last().drop_last() =~= Seq::empty());
    assert(a0!=a1 && b0!=b1 && a0!=b0 && a0!=b1 && a1!=b0 && a1!=b1) by {
        assert(seq![0u8][0]!=seq![1u8][0] && seq![12u8][0]!=seq![34u8][0]);
        assert(a0.1[0]!=a1.1[0] && b0.1[0]!=b1.1[0]);
        assert(a0.1[1]!=b0.1[1] && a0.1[1]!=b1.1[1] && a1.1[1]!=b0.1[1] && a1.1[1]!=b1.1[1]);
    }
    probe_byte(0,12);probe_byte(1,12);probe_byte(0,34);probe_byte(1,34);
    reveal_with_fuel(dist::weight,3);
    reveal_with_fuel(dist::expectation,3);
    reveal_with_fuel(public::support,3);
    reveal_with_fuel(public::excess_sum,3);
}

}
