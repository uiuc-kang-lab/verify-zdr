//! Positive observations on the receipt-gated staged pipe at arbitrary stops.
use crate::{checked_slot_reads as reads, joined_slot_handoff as slot, mailbox_pipe as fifo};
use vstd::prelude::*;

verus! {

// Times are monotonic samples. A nonempty successful write requires the
// buffered source, the public staging target and a visible positive receipt.
// Missing installation, failed writes and cancellation may suppress a write.
pub enum Action {
    Qualified(bool), Install, Buffered, Write(bool), Close, Probe(fifo::Probe,fifo::Return), Other,
}
pub struct Step {pub at:nat,pub action:Action}
pub struct State {
    pub now:nat,pub receipt:Option<(nat,bool)>,pub installed:bool,pub buffered:bool,
    pub write_time:Option<nat>,pub closed:bool,pub cursor:nat,pub reply:Option<fifo::Reply>,
}

pub open spec fn visible(r:Option<(nat,bool)>,delay:nat,at:nat)->bool {
    r matches Some((stamp,true)) && stamp+delay<=at
}
pub open spec fn advance(s:State,t:Step,target:nat,delay:nat,body:Seq<u8>)->State {
    let base=State{now:t.at,reply:None,..s};
    if t.at<s.now {s} else {
        match t.action {
            Action::Qualified(bit) if s.receipt.is_none() =>
                State{receipt:Some((t.at,bit)),..base},
            Action::Install if s.receipt.is_some()=>State{installed:true,..base},
            Action::Buffered=>State{buffered:true,..base},
            Action::Close=>State{closed:true,..base},
            Action::Write(ok) if ok && !s.closed && s.buffered && s.write_time.is_none() &&
                body.len()>0 && target<=t.at && s.installed && visible(s.receipt,delay,t.at) =>
                State{write_time:Some(t.at),..base},
            Action::Probe(q,r)=>{
                let snap=fifo::Snapshot{owner:Seq::empty(),appended:s.write_time.is_some(),closed:s.closed};
                let reply=fifo::row(fifo::Step{metadata:(),result:r,pipe:snap},s.cursor,body,q).1;
                State{reply,cursor:s.cursor+fifo::consumed(reply),..base}
            },
            _=>base,
        }
    }
}
pub open spec fn run(ts:Seq<Step>,target:nat,delay:nat,body:Seq<u8>)->State decreases ts.len() {
    if ts.len()==0 {
        State{now:0,receipt:None,installed:false,buffered:false,write_time:None,closed:false,cursor:0,reply:None}
    } else {advance(run(ts.drop_last(),target,delay,body),ts.last(),target,delay,body)}
}
pub proof fn genuine_stop(ts:Seq<Step>,target:nat,delay:nat,body:Seq<u8>)
    ensures ({
        let s=run(ts,target,delay,body);
        &&& s.cursor<=body.len()
        &&& s.write_time matches Some(t) ==> s.installed && target<=t<=s.now && visible(s.receipt,delay,t)
        &&& reads::positive_reply(s.reply) ==> s.write_time.is_some() &&
            target<=s.now && visible(s.receipt,delay,s.now)
    }),
    decreases ts.len(),
{
    if ts.len()>0 {
        let p=ts.drop_last();let s=run(p,target,delay,body);let t=ts.last();
        genuine_stop(p,target,delay,body);
        if let Action::Probe(q,r)=t.action {
            if let fifo::Return::Ordinary(n)=r {
                if let fifo::Probe::Read(cap)=fifo::effective(q,n) {
                    let snap=fifo::Snapshot{owner:Seq::empty(),appended:s.write_time.is_some(),closed:s.closed};
                    let reply=fifo::probe(snap,s.cursor,body,fifo::Probe::Read(cap));
                    if !snap.appended {assert(!reads::positive_reply(Some(reply)));}
                }
            }
        }
    }
}

// At the actual cover stop, an elapsed absolute wait supplies GatePassed.
// While no such return has occurred no sampled count or byte reply can be
// positive. This includes empty reads, errors and intermediate slot actions.
pub proof fn cover_before_gate<H>(ticks:Seq<reads::Tick<H>>,f:Option<Seq<u8>>)
    requires !reads::run(ticks,f).cuts.contains(slot::Cut::GatePassed),
    ensures forall|i:int| 0<=i<reads::run(ticks,f).history.len() ==>
        !reads::positive_reply(#[trigger] reads::run(ticks,f).history[i].1),
    decreases ticks.len(),
{
    if ticks.len()>0 {
        let p=ticks.drop_last();let s=reads::run(p,f);let t=ticks.last();
        let e=reads::run(ticks,f);
        if let reads::Op::Control(c)=t.op {
            if s.cuts.contains(slot::Cut::GatePassed) {
                let i=choose|i:int| 0<=i<s.cuts.len() && s.cuts[i]==slot::Cut::GatePassed;
                assert(e.cuts[i]==slot::Cut::GatePassed);
                assert(e.cuts.contains(slot::Cut::GatePassed));
            }
        }
        cover_before_gate(p,f);reads::stopped_reads(p,f);slot::stopped(s.cuts,f);
        assert(s.published==0);
        if e.history!=s.history {
            assert(e.history.drop_last() =~= s.history);
            if let reads::Op::Probe(q,r)=t.op {
                assert(!reads::positive_reply(reads::observe(s,t.metadata,q,r,reads::body(f)).1));
            }
            assert forall|i:int| 0<=i<e.history.len() implies !reads::positive_reply(#[trigger] e.history[i].1) by {
                if i<s.history.len() {assert(e.history[i]==s.history[i]);}
                else {assert(e.history[i]==e.history.last());}
            }
        }
    }
}
// Clock evidence is required only for the completed gate wait. For every
// prefix stopped before its target the slot theorem excludes both kinds of
// positive recipient observation, including on partial/failed histories.
pub proof fn cover_clock_stop<H>(ticks:Seq<reads::Tick<H>>,f:Option<Seq<u8>>,
    receipt:Option<(nat,bool)>,delay:nat,stop:nat)
    requires forall|i:int| 0<=i<ticks.len() && (#[trigger] ticks[i]).op==reads::Op::Control(slot::Cut::GatePassed)
        ==> visible(receipt,delay,stop),
        !visible(receipt,delay,stop),
    ensures forall|i:int| 0<=i<reads::run(ticks,f).history.len() ==>
        !reads::positive_reply(#[trigger] reads::run(ticks,f).history[i].1),
{
    no_gate_cut(ticks,f);
    cover_before_gate(ticks,f);
}
proof fn no_gate_cut<H>(ticks:Seq<reads::Tick<H>>,f:Option<Seq<u8>>)
    requires forall|i:int|0<=i<ticks.len() ==> (#[trigger] ticks[i]).op!=reads::Op::Control(slot::Cut::GatePassed),
    ensures !reads::run(ticks,f).cuts.contains(slot::Cut::GatePassed),
    decreases ticks.len(),
{
    if ticks.len()>0 {
        let p=ticks.drop_last();no_gate_cut(p,f);
        let t=ticks.last();let s=reads::run(p,f);let end=reads::run(ticks,f);
        assert(t.op!=reads::Op::Control(slot::Cut::GatePassed));
        if let reads::Op::Control(c)=t.op {
            if end.cuts.contains(slot::Cut::GatePassed) {
                let i=choose|i:int|0<=i<end.cuts.len() && end.cuts[i]==slot::Cut::GatePassed;
                if i<s.cuts.len() {assert(s.cuts[i]==slot::Cut::GatePassed);}
            }
        }
    }
}

}

verus! {

// The stage and its non-writing guard start open once the enrolled pipe is
// acquired. A release is the kernel effect, inside its observed call bracket.
// A failed close that has not released its descriptor leaves the state alone.
pub enum WriterEvent {
    Qualified(bool), Install, Buffered, Write(bool), FinishStage,
    AbortStage, RetireGuard, TeardownGuard, Other,
}
pub struct WriterCut {pub at:nat,pub event:WriterEvent}
pub struct Writers {
    pub stage:State,pub stage_aborted:bool,pub guard_retired:bool,pub guard_dropped:bool,
}
pub struct Times {pub target:nat,pub retirement:nat,pub delay:nat}
pub open spec fn gate(s:State,t:Times,at:nat)->bool {
    s.installed && t.target<=at && (s.receipt matches Some((r,_)) && r+t.delay<=at)
}
pub open spec fn last_closed(w:Writers)->bool {
    w.stage.closed && (w.guard_retired || w.guard_dropped)
}
pub open spec fn writer_step(w:Writers,t:WriterCut,c:Times,b:Seq<u8>)->Writers {
    if t.at<w.stage.now {w} else {
        let s=w.stage;
        let action=match t.event {
            WriterEvent::Qualified(bit)=>Action::Qualified(bit),WriterEvent::Install=>Action::Install,
            WriterEvent::Buffered=>Action::Buffered,WriterEvent::Write(ok)=>Action::Write(ok),
            // An empty buffered source still waits for the qualified visible
            // receipt of either bit. A normal nonempty finish follows its write.
            WriterEvent::FinishStage if s.buffered && gate(s,c,t.at) &&
                (b.len()==0 || s.write_time.is_some())=>Action::Close,
            WriterEvent::AbortStage=>Action::Close,_=>Action::Other,
        };
        Writers {stage:advance(s,Step{at:t.at,action},c.target,c.delay,b),
            stage_aborted:w.stage_aborted || (!s.closed && t.event is AbortStage),
            guard_retired:w.guard_retired || (!w.guard_dropped && t.event is RetireGuard && t.at>=c.retirement),
            guard_dropped:w.guard_dropped || (!w.guard_retired && t.event is TeardownGuard)}
    }
}
pub open spec fn writers(cuts:Seq<WriterCut>,c:Times,b:Seq<u8>)->Writers decreases cuts.len() {
    if cuts.len()==0 {Writers{stage:run(Seq::empty(),c.target,c.delay,b),stage_aborted:false,
        guard_retired:false,guard_dropped:false}}
    else {writer_step(writers(cuts.drop_last(),c,b),cuts.last(),c,b)}
}
pub proof fn before_gate(cuts:Seq<WriterCut>,c:Times,b:Seq<u8>)
    ensures ({
        let w=writers(cuts,c,b);let s=w.stage;
        &&& w.guard_retired ==> c.retirement<=s.now && !w.guard_dropped
        &&& w.stage_aborted ==> s.closed
        &&& s.write_time.is_some() ==> gate(s,c,s.now) && s.receipt.unwrap().1
        &&& s.closed && !w.stage_aborted ==> gate(s,c,s.now)
        &&& !gate(s,c,s.now) ==> (last_closed(w)==(w.stage_aborted && (w.guard_retired || w.guard_dropped)))
        &&& !gate(s,c,s.now) && s.now<c.retirement ==> (last_closed(w)==(w.stage_aborted && w.guard_dropped))
    })
    decreases cuts.len()
{
    if cuts.len()>0 {before_gate(cuts.drop_last(),c,b);}
}

pub open spec fn sampled_pipe(w:Writers)->fifo::Snapshot {
    fifo::Snapshot {owner:Seq::empty(),appended:w.stage.write_time.is_some(),closed:last_closed(w)}
}
pub open spec fn terminal(r:Option<fifo::Reply>)->bool {
    match r {Some(fifo::Reply::Eof) | Some(fifo::Reply::Poll(_,true))=>true,_=>false}
}
pub open spec fn closure_sensitive(q:fifo::Probe,r:fifo::Return)->bool {
    match r {fifo::Return::Ordinary(n)=>match fifo::effective(q,n) {
        fifo::Probe::Poll=>true,fifo::Probe::Read(cap)=>cap>0,_=>false},_=>false}
}
// No kernel closure information is added to the actual observation. A pending
// or errored probe, count, and zero-sized successful read cannot sample it.
pub open spec fn empty_reply(q:fifo::Probe,r:fifo::Return,closed:bool)->Option<fifo::Reply> {
    match r {
        fifo::Return::Pending=>None,fifo::Return::Error(e) if e==11=>Some(fifo::Reply::Again),
        fifo::Return::Error(e)=>Some(fifo::Reply::Error(e)),
        fifo::Return::Ordinary(n)=>Some(match fifo::effective(q,n) {
            fifo::Probe::Poll=>fifo::Reply::Poll(false,closed),fifo::Probe::Count=>fifo::Reply::Count(0),
            fifo::Probe::Read(cap)=>if cap==0 {fifo::Reply::Bytes(Seq::empty())}
                else if closed {fifo::Reply::Eof} else {fifo::Reply::Again},
        }),
    }
}
pub proof fn exact_early_probe<H>(cuts:Seq<WriterCut>,c:Times,b:Seq<u8>,
    q:fifo::Probe,r:fifo::Return,metadata:H)
    requires !gate(writers(cuts,c,b).stage,c,writers(cuts,c,b).stage.now),
    ensures ({
        let w=writers(cuts,c,b);
        let v=fifo::row(fifo::Step{metadata,result:r,pipe:sampled_pipe(w)},0,b,q);
        let last=w.stage_aborted && (w.guard_retired || w.guard_dropped);
        &&& v==(metadata,empty_reply(q,r,last))
        &&& terminal(v.1)==(closure_sensitive(q,r) && last)
        &&& !reads::positive_reply(v.1) && fifo::consumed(v.1)==0
    })
{
    before_gate(cuts,c,b);
    if let fifo::Return::Ordinary(n)=r {
        if let fifo::Probe::Read(k)=fifo::effective(q,n) {
            if k==0 {assert(b.subrange(0,0) =~= Seq::<u8>::empty());}
        }
    }
}

// Exact incremental difference at aligned calls. Differences in exception
// time matter only if two descriptor releases have reached opposite sides
// of the actual observation. The guard can also mask stage failure entirely.
pub proof fn paired_probe<H>(a:Seq<WriterCut>,b:Seq<WriterCut>,ca:Times,cb:Times,x:Seq<u8>,y:Seq<u8>,
    q:fifo::Probe,r:fifo::Return,m:H)
    requires !gate(writers(a,ca,x).stage,ca,writers(a,ca,x).stage.now),
        !gate(writers(b,cb,y).stage,cb,writers(b,cb,y).stage.now),
    ensures ({
        let l=writers(a,ca,x);let v=writers(b,cb,y);
        let rl=fifo::row(fifo::Step{metadata:m,result:r,pipe:sampled_pipe(l)},0,x,q);
        let rr=fifo::row(fifo::Step{metadata:m,result:r,pipe:sampled_pipe(v)},0,y,q);
        (rl!=rr)==(closure_sensitive(q,r) && last_closed(l)!=last_closed(v))
    }),
{
    exact_early_probe(a,ca,x,q,r,m);
    exact_early_probe(b,cb,y,q,r,m);
}

pub proof fn exceptional_hangup(c:Times,b:Seq<u8>,at:nat)
    requires at>=c.retirement,
    ensures ({
        let close=WriterCut{at,event:WriterEvent::RetireGuard};
        let x=writers(seq![WriterCut{at,event:WriterEvent::AbortStage},close],c,b);
        let y=writers(seq![close],c,b);
        let probe=|w:Writers,q:fifo::Probe|fifo::probe(sampled_pipe(w),0,b,q);
        &&& !gate(x.stage,c,at) && !gate(y.stage,c,at)
        &&& probe(x,fifo::Probe::Poll)==fifo::Reply::Poll(false,true)
        &&& probe(y,fifo::Probe::Poll)==fifo::Reply::Poll(false,false)
        &&& probe(x,fifo::Probe::Read(1))==fifo::Reply::Eof
        &&& probe(y,fifo::Probe::Read(1))==fifo::Reply::Again
        &&& probe(x,fifo::Probe::Count)==probe(y,fifo::Probe::Count)
    })
{reveal_with_fuel(writers,4);}

pub struct ProbeCut<H> {pub cuts:Seq<WriterCut>,pub at:nat,pub metadata:H,pub result:fifo::Return}
#[verifier::reject_recursive_types(H)]
pub struct Arm<H> {
    pub times:Times,pub body:Seq<u8>,pub cut:spec_fn(fifo::History<H>)->ProbeCut<H>,
}
pub open spec fn driver<H>(a:Arm<H>)->fifo::Driver<H> {
    |h:fifo::History<H>|{
        let cut=(a.cut)(h);
        fifo::Step {metadata:cut.metadata,result:cut.result,pipe:sampled_pipe(writers(cut.cuts,a.times,a.body))}
    }
}
pub open spec fn pre<H>(a:Arm<H>,h:fifo::History<H>)->bool {
    let cut=(a.cut)(h);let s=writers(cut.cuts,a.times,a.body).stage;
    s.now<=cut.at && !gate(s,a.times,cut.at)
}
pub open spec fn pre_row<H>(a:Arm<H>,h:fifo::History<H>,q:fifo::Probe)->fifo::Row<H> {
    let cut=(a.cut)(h);let w=writers(cut.cuts,a.times,a.body);
    (cut.metadata,empty_reply(q,cut.result,w.stage_aborted && (w.guard_retired || w.guard_dropped)))
}
// Follow the original reader through its first unequal row or original stop.
// None ends this pre-gate comparison when a gate opens on either execution.
pub open spec fn compare<H>(h:fifo::History<H>,n:nat,reader:fifo::Reader<H>,a:Arm<H>,b:Arm<H>)
    ->Option<bool> decreases n
{
    if n==0 || reader(h).is_none() {Some(true)}
    else if !pre(a,h) || !pre(b,h) {None}
    else {
        let q=reader(h).unwrap();let l=pre_row(a,h,q);let r=pre_row(b,h,q);
        if l!=r {Some(false)} else {compare(h.push(l),(n-1) as nat,reader,a,b)}
    }
}
pub proof fn pre_gate_histories<H>(h:fifo::History<H>,n:nat,reader:fifo::Reader<H>,a:Arm<H>,b:Arm<H>)
    ensures compare(h,n,reader,a,b) matches Some(equal) ==> equal==
        (fifo::transcript(h,0,a.body,n,reader,driver(a))==fifo::transcript(h,0,b.body,n,reader,driver(b))),
    decreases n,
{
    if n>0 && reader(h).is_some() && pre(a,h) && pre(b,h) {
        let q=reader(h).unwrap();let ca=(a.cut)(h);let cb=(b.cut)(h);
        exact_early_probe(ca.cuts,a.times,a.body,q,ca.result,ca.metadata);
        exact_early_probe(cb.cuts,b.times,b.body,q,cb.result,cb.metadata);
        let l=pre_row(a,h,q);let r=pre_row(b,h,q);
        let x=fifo::transcript(h,0,a.body,n,reader,driver(a));let y=fifo::transcript(h,0,b.body,n,reader,driver(b));
        assert(x[0]==l && y[0]==r);
        if l==r {
            let k=(n-1) as nat;
            pre_gate_histories(h.push(l),k,reader,a,b);
            assert(x.drop_first() =~= fifo::transcript(h.push(l),0,a.body,k,reader,driver(a)));
            assert(y.drop_first() =~= fifo::transcript(h.push(l),0,b.body,k,reader,driver(b)));
        }
    }
}

// For the particular HUP/EOF test, opposite differences can cancel in a
// coupling. Use the signed difference of the two discordant masses; summing
// them is the corresponding upper bound for disagreement on this bit.
pub open spec fn shown<H>(a:Arm<H>,h:fifo::History<H>,q:fifo::Probe)->bool {
    terminal(fifo::row(driver(a)(h),0,a.body,q).1)
}
pub open spec fn early_close<H>(a:Arm<H>,h:fifo::History<H>,q:fifo::Probe)->bool {
    let cut=(a.cut)(h);let w=writers(cut.cuts,a.times,a.body);
    closure_sensitive(q,cut.result) && w.stage_aborted && (w.guard_retired || w.guard_dropped)
}
pub proof fn terminal_law<H>(n:nat,w:spec_fn(nat)->real,a:spec_fn(nat)->Arm<H>,b:spec_fn(nat)->Arm<H>,
    h:spec_fn(nat)->fifo::History<H>,q:spec_fn(nat)->fifo::Probe)
    requires forall|i:nat|i<n ==> pre(#[trigger] a(i),h(i)) && pre(b(i),h(i)),
    ensures ({
        let l=|i:nat|shown(a(i),h(i),q(i));let r=|i:nat|shown(b(i),h(i),q(i));
        let only_l=|i:nat|early_close(a(i),h(i),q(i)) && !early_close(b(i),h(i),q(i));
        let only_r=|i:nat|!early_close(a(i),h(i),q(i)) && early_close(b(i),h(i),q(i));
        crate::read_risk::event_mass(n,w,l)-crate::read_risk::event_mass(n,w,r)==
            crate::read_risk::event_mass(n,w,only_l)-crate::read_risk::event_mass(n,w,only_r)
    })
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;terminal_law(i,w,a,b,h,q);
        let a0=a(i);let b0=b(i);let k=h(i);let la=(a0.cut)(k);let rb=(b0.cut)(k);
        exact_early_probe(la.cuts,a0.times,a0.body,q(i),la.result,la.metadata);
        exact_early_probe(rb.cuts,b0.times,b0.body,q(i),rb.result,rb.metadata);
        if shown(a0,k,q(i)) {} else {}
        if shown(b0,k,q(i)) {} else {}
    }
}

// Arbitrary paired histories and body lengths, observed at their original
// stops. The mass of pre-gate discrepancies is exact for joint-history
// disagreement on audited pairs. Unclassified post-gate pairs retain unit cost.
// The case includes each private reader/test seed and any retained state.
// Coupled arms can carry different cases; only equality earns credit.
pub proof fn pre_gate_bound<H,C>(n:nat,w:spec_fn(nat)->real,a:spec_fn(nat)->Arm<H>,b:spec_fn(nat)->Arm<H>,
    left_case:spec_fn(nat)->C,right_case:spec_fn(nat)->C,
    reader:spec_fn(C)->fifo::Reader<H>,fuel:nat,test:spec_fn(C,fifo::History<H>)->bool)
    requires forall|i:nat|i<n ==> #[trigger] w(i)>=0real,
    ensures ({
        let h=Seq::empty();
        let x=|i:nat|if test(left_case(i),fifo::transcript(h,0,a(i).body,fuel,reader(left_case(i)),driver(a(i)))) {1real} else {0real};
        let y=|i:nat|if test(right_case(i),fifo::transcript(h,0,b(i).body,fuel,reader(right_case(i)),driver(b(i)))) {1real} else {0real};
        let gap=crate::read_risk::avg(n,w,x)-crate::read_risk::avg(n,w,y);
        let cost=crate::read_risk::avg(n,w,|i:nat|if left_case(i)==right_case(i) && compare(h,fuel,reader(left_case(i)),a(i),b(i))==Some(true) {0real} else {1real});
        -cost<=gap<=cost
    })
{
    let h=Seq::empty();
    let x=|i:nat|if test(left_case(i),fifo::transcript(h,0,a(i).body,fuel,reader(left_case(i)),driver(a(i)))) {1real} else {0real};
    let y=|i:nat|if test(right_case(i),fifo::transcript(h,0,b(i).body,fuel,reader(right_case(i)),driver(b(i)))) {1real} else {0real};
    let e=|i:nat|if left_case(i)==right_case(i) && compare(h,fuel,reader(left_case(i)),a(i),b(i))==Some(true) {0real} else {1real};
    assert forall|i:nat|i<n implies #[trigger] w(i)>=0real && (w(i)>0real ==> -e(i)<=x(i)-y(i)<=e(i)) by {
        assert(w(i)>=0real);
        if left_case(i)==right_case(i) {pre_gate_histories(h,fuel,reader(left_case(i)),a(i),b(i));}
    }
    crate::receipt_time_profile::residual_advantage(n,w,x,y,e);
}

} // verus!

use crate::checked_slot_reconstruction as rec;
verus! {

// For the observation theorems below, each Arm.body is the byte sequence
// actually admitted at that arm's modeled kernel publication. A failed short
// return can have admitted a strict prefix of its intended payload. Binding
// the two is a separate producer obligation. The reader is the sole consumer.
pub open spec fn queued(w:Writers,pos:nat,len:nat)->nat {
    if w.stage.write_time.is_some() { (len-pos) as nat } else {0}
}
pub open spec fn probe_shape(w:Writers,pos:nat,len:nat,q:fifo::Probe,r:fifo::Return)->Option<rec::ReadShape> {
    let unread=queued(w,pos,len);let hup=last_closed(w);
    match r {
        fifo::Return::Pending=>None,
        fifo::Return::Error(e) if e==11=>Some(rec::ReadShape::Again),
        fifo::Return::Error(e)=>Some(rec::ReadShape::Error(e)),
        fifo::Return::Ordinary(limit)=>Some(match fifo::effective(q,limit) {
            fifo::Probe::Count=>rec::ReadShape::Count(unread),
            fifo::Probe::Poll=>rec::ReadShape::Poll(unread>0,hup),
            fifo::Probe::Read(cap) if cap==0 || unread>0=>
                rec::ReadShape::Bytes(if cap<unread {cap} else {unread}),
            fifo::Probe::Read(_) if hup=>rec::ReadShape::Eof,
            fifo::Probe::Read(_)=>rec::ReadShape::Again,
        }),
    }
}
pub open spec fn width(s:Option<rec::ReadShape>)->nat {
    match s {Some(rec::ReadShape::Bytes(n))=>n,_=>0}
}
pub proof fn sampled_width<H>(w:Writers,pos:nat,body:Seq<u8>,q:fifo::Probe,r:fifo::Return,m:H)
    requires pos<=body.len(),
    ensures ({
        let shape=probe_shape(w,pos,body.len(),q,r);
        let actual=fifo::row(fifo::Step{metadata:m,result:r,pipe:sampled_pipe(w)},pos,body,q);
        let n=width(shape);
        &&& (match actual.1 {Some(reply)=>Some(rec::shape(reply)),None=>None})==shape
        &&& fifo::consumed(actual.1)==n && pos+n<=body.len()
        &&& actual.1==(match shape {Some(s)=>Some(rec::expand(s,body,pos)),None=>None})
        &&& reads::bytes(actual.1)==body.subrange(pos as int,(pos+n) as int)
    }),
{
    assert(body.subrange(pos as int,pos as int) =~= Seq::<u8>::empty());
    if let fifo::Return::Ordinary(limit)=r {
        if let fifo::Probe::Read(cap)=fifo::effective(q,limit) {
            let available=queued(w,pos,body.len());
            let n=if cap<available {cap} else {available};
            if w.stage.write_time.is_some() {
                let end=if pos+cap<body.len() {pos+cap} else {body.len()};
                assert(end==pos+n);
            }
        }
    }
}

pub open spec fn shape_at<H>(a:Arm<H>,h:fifo::History<H>,pos:nat,q:fifo::Probe)->Option<rec::ReadShape> {
    let c=(a.cut)(h);
    probe_shape(writers(c.cuts,a.times,a.body),pos,a.body.len(),q,c.result)
}
// Use the common original cursor only while preceding observations agree.
// A different unobserved private suffix, unsampled queue length, or stage
// completion time earns full credit when the current operation cannot see it.
pub open spec fn matching_cut<H>(a:Arm<H>,b:Arm<H>,h:fifo::History<H>,pos:nat,q:fifo::Probe)->bool {
    let x=shape_at(a,h,pos,q);let y=shape_at(b,h,pos,q);let end=(pos+width(x)) as int;
    &&& (a.cut)(h).metadata==(b.cut)(h).metadata
    &&& x==y
    &&& a.body.subrange(pos as int,end)==b.body.subrange(pos as int,(pos+width(y)) as int)
}
pub proof fn same_sample<H>(a:Arm<H>,b:Arm<H>,h:fifo::History<H>,pos:nat,q:fifo::Probe)
    requires pos<=a.body.len(),pos<=b.body.len(),
    ensures ({
        let x=fifo::row(driver(a)(h),pos,a.body,q);
        let y=fifo::row(driver(b)(h),pos,b.body,q);
        &&& (x==y)==matching_cut(a,b,h,pos,q)
        &&& pos+fifo::consumed(x.1)<=a.body.len() && pos+fifo::consumed(y.1)<=b.body.len()
    })
{
    let ca=(a.cut)(h);let cb=(b.cut)(h);
    sampled_width(writers(ca.cuts,a.times,a.body),pos,a.body,q,ca.result,ca.metadata);
    sampled_width(writers(cb.cuts,b.times,b.body),pos,b.body,q,cb.result,cb.metadata);
    if matching_cut(a,b,h,pos,q) {
        if let Some(rec::ReadShape::Bytes(n))=shape_at(a,h,pos,q) {
            assert(a.body.subrange(pos as int,(pos+n) as int)==b.body.subrange(pos as int,(pos+n) as int));
        }
    }
}

pub open spec fn first_mismatch<H>(a:Arm<H>,b:Arm<H>,h:fifo::History<H>,pos:nat,
    lfuel:nat,rfuel:nat,reader:fifo::Reader<H>)->Option<nat> decreases lfuel
{
    if reader(h).is_none() || (lfuel==0 && rfuel==0) {None}
    else if lfuel==0 || rfuel==0 {Some(0)}
    else {
        let q=reader(h).unwrap();
        if !matching_cut(a,b,h,pos,q) {Some(0)} else {
            let row=fifo::row(driver(a)(h),pos,a.body,q);
            match first_mismatch(a,b,h.push(row),pos+fifo::consumed(row.1),(lfuel-1) as nat,(rfuel-1) as nat,reader) {
                Some(i)=>Some(i+1),None=>None,
            }
        }
    }
}
pub proof fn stopped_staged_reader<H>(a:Arm<H>,b:Arm<H>,h:fifo::History<H>,pos:nat,
    lfuel:nat,rfuel:nat,reader:fifo::Reader<H>)
    requires pos<=a.body.len(),pos<=b.body.len(),
    ensures ({
        let x=fifo::transcript(h,pos,a.body,lfuel,reader,driver(a));
        let y=fifo::transcript(h,pos,b.body,rfuel,reader,driver(b));
        match first_mismatch(a,b,h,pos,lfuel,rfuel,reader) {
            None=>x==y,
            Some(i)=>i<=x.len() && i<=y.len() && x.take(i as int)==y.take(i as int) &&
                ((i==x.len() && i<y.len()) || (i<x.len() && i==y.len()) ||
                 (i<x.len() && i<y.len() && x[i as int]!=y[i as int])),
        }
    }),
    decreases lfuel,
{
    let x=fifo::transcript(h,pos,a.body,lfuel,reader,driver(a));let y=fifo::transcript(h,pos,b.body,rfuel,reader,driver(b));
    assert(x.take(0) =~= y.take(0));
    if lfuel>0 && rfuel>0 && reader(h).is_some() {
        let q=reader(h).unwrap();let l=fifo::row(driver(a)(h),pos,a.body,q);let r=fifo::row(driver(b)(h),pos,b.body,q);
        same_sample(a,b,h,pos,q);
        assert(x[0]==l && y[0]==r);
        if l==r {
            let p=pos+fifo::consumed(l.1);let kl=(lfuel-1) as nat;let kr=(rfuel-1) as nat;let next=h.push(l);
            stopped_staged_reader(a,b,next,p,kl,kr,reader);
            let left=fifo::transcript(next,p,a.body,kl,reader,driver(a));let right=fifo::transcript(next,p,b.body,kr,reader,driver(b));
            assert(x =~= seq![l]+left);assert(y =~= seq![r]+right);
            if let Some(i)=first_mismatch(a,b,next,p,kl,kr,reader) {
                assert(x.take((i+1) as int) =~= seq![l]+left.take(i as int));
                assert(y.take((i+1) as int) =~= seq![r]+right.take(i as int));
                if i<left.len() && i<right.len() {
                    assert(x[(i+1) as int]==left[i as int] && y[(i+1) as int]==right[i as int]);
                }
            }
        }
    }
}

// Partial assignments preserve the separate laws of original stopped arms.
// Private tests and readers retain their original state and randomness. Only
// equal-case pairs with no sampled mismatch earn coupling credit.
pub proof fn staged_test_bound<H,C>(na:nat,nb:nat,m:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,
    weights:spec_fn(nat)->real,li:spec_fn(nat)->nat,ri:spec_fn(nat)->nat,
    a:spec_fn(nat)->Arm<H>,b:spec_fn(nat)->Arm<H>,lc:spec_fn(nat)->C,rc:spec_fn(nat)->C,
    reader:spec_fn(C)->fifo::Reader<H>,lf:spec_fn(nat)->nat,rf:spec_fn(nat)->nat,test:spec_fn(C,fifo::History<H>)->bool)
    requires crate::read_risk::sum(na,p)==1real,crate::read_risk::sum(nb,q)==1real,
        forall|i:nat|i<na ==> crate::read_risk::projected_mass(m,weights,li,i)<=#[trigger] p(i),
        forall|i:nat|i<nb ==> crate::read_risk::projected_mass(m,weights,ri,i)<=#[trigger] q(i),
        forall|i:nat|i<m ==> #[trigger] weights(i)>=0real && li(i)<na && ri(i)<nb,
    ensures ({
        let h=Seq::empty();
        let x=|i:nat|if test(lc(i),fifo::transcript(h,0,a(i).body,lf(i),reader(lc(i)),driver(a(i)))) {1real} else {0real};
        let y=|i:nat|if test(rc(i),fifo::transcript(h,0,b(i).body,rf(i),reader(rc(i)),driver(b(i)))) {1real} else {0real};
        let cost=|i:nat|if lc(li(i))!=rc(ri(i)) ||
            first_mismatch(a(li(i)),b(ri(i)),h,0,lf(li(i)),rf(ri(i)),reader(lc(li(i)))).is_some() {1real} else {0real};
        let gap=crate::read_risk::avg(na,p,x)-crate::read_risk::avg(nb,q,y);
        let limit=1real-crate::read_risk::avg(m,weights,|i:nat|1real-cost(i));
        -limit<=gap<=limit
    })
{
    let h=Seq::empty();
    let x=|i:nat|if test(lc(i),fifo::transcript(h,0,a(i).body,lf(i),reader(lc(i)),driver(a(i)))) {1real} else {0real};
    let y=|i:nat|if test(rc(i),fifo::transcript(h,0,b(i).body,rf(i),reader(rc(i)),driver(b(i)))) {1real} else {0real};
    let cost=|i:nat|if lc(li(i))!=rc(ri(i)) ||
        first_mismatch(a(li(i)),b(ri(i)),h,0,lf(li(i)),rf(ri(i)),reader(lc(li(i)))).is_some() {1real} else {0real};
    assert forall|k:nat|k<m implies #[trigger] weights(k)>=0real && li(k)<na && ri(k)<nb
        && -cost(k)<=x(li(k))-y(ri(k))<=cost(k) by {
        assert(weights(k)>=0real);
        if cost(k)==0real {
            stopped_staged_reader(a(li(k)),b(ri(k)),h,0,lf(li(k)),rf(ri(k)),reader(lc(li(k))));
        }
    }
    crate::read_risk::transport_bound(na,nb,m,p,q,weights,li,ri,x,y,cost);
}

} // verus!

verus! {
// One pipe's write references, starting immediately after pipe2. A holder
// identifies an fd-table entry or another kernel reference (such as an
// in-flight transfer). Duplicating or replacing another holder can keep the
// pipe open after both enrolled closes.
pub enum PipeChange { Bind(nat,bool), Copy(nat,nat), CloseStage, CloseGuard }

pub open spec fn assign(s:Set<nat>,dst:nat,live:bool)->Set<nat> {
    if live {s.insert(dst)} else {s.remove(dst)}
}
pub open spec fn references(s:Set<nat>,w:nat,g:nat,events:Seq<PipeChange>)->Set<nat> decreases events.len() {
    if events.len()==0 {s} else {
        let p=references(s,w,g,events.drop_last());
        match events.last() {
            PipeChange::Bind(dst,live)=>assign(p,dst,live),
            PipeChange::Copy(src,dst)=>assign(p,dst,p.contains(src)),
            PipeChange::CloseStage=>p.remove(w),
            PipeChange::CloseGuard=>p.remove(g),
        }
    }
}
pub open spec fn preserves_ends(event:PipeChange,w:nat,g:nat)->bool {
    match event {
        PipeChange::Bind(dst,_) | PipeChange::Copy(_,dst)=>dst!=w && dst!=g,
        _=>true,
    }
}

// The actual successful duplicate reads the staged writer binding and
// installs it at the fresh guard entry in their shared file table.
pub proof fn guard_references(initial:Set<nat>,w:nat,g:nat,events:Seq<PipeChange>)
    requires w!=g, initial.contains(w), !initial.contains(g),
        forall|i:int| 0<=i<events.len() ==> preserves_ends(#[trigger] events[i],w,g),
    ensures ({
        let dup=assign(initial,g,initial.contains(w));
        let live=references(dup,w,g,events);
        let both=events.contains(PipeChange::CloseStage) && events.contains(PipeChange::CloseGuard);
        &&& live.contains(w)==!events.contains(PipeChange::CloseStage)
        &&& live.contains(g)==!events.contains(PipeChange::CloseGuard)
        &&& (live==Set::<nat>::empty())==(both && live.remove(w).remove(g)==Set::<nat>::empty())
    }),
    decreases events.len(),
{
    let dup=assign(initial,g,initial.contains(w));
    if events.len()>0 {
        let prefix=events.drop_last();
        assert forall|i:int| 0<=i<prefix.len() implies preserves_ends(#[trigger] prefix[i],w,g) by {
            assert(prefix[i]==events[i]);
        }
        guard_references(initial,w,g,prefix);
        assert(events =~= prefix.push(events.last()));
        vstd::seq_lib::lemma_seq_contains_after_push(prefix,events.last(), PipeChange::CloseStage);
        vstd::seq_lib::lemma_seq_contains_after_push(prefix,events.last(), PipeChange::CloseGuard);
    }
    let live=references(dup,w,g,events);
    if !live.contains(w) && !live.contains(g) {assert(live.remove(w).remove(g) =~= live);}
}

// The two-close abstraction overstates hangup exactly at a stop where both
// enrolled descriptors closed but an additional write reference survives.
pub proof fn descriptor_hangup(initial:Set<nat>,w:nat,g:nat,events:Seq<PipeChange>,state:Writers)
    requires w!=g,initial.contains(w),!initial.contains(g),
        forall|i:int| 0<=i<events.len() ==> preserves_ends(#[trigger] events[i],w,g),
        state.stage.closed==events.contains(PipeChange::CloseStage),
        (state.guard_retired || state.guard_dropped)==events.contains(PipeChange::CloseGuard),
    ensures ({
        let live=references(assign(initial,g,initial.contains(w)),w,g,events);
        let actual=live==Set::<nat>::empty();
        let model=sampled_pipe(state).closed;
        &&& actual ==> model
        &&& (actual!=model)==(model && live.remove(w).remove(g)!=Set::<nat>::empty())
    }),
{
    guard_references(initial,w,g,events);
}
}

verus! {
pub open spec fn samples_hangup(s:fifo::Snapshot,pos:nat,b:Seq<u8>,q:fifo::Probe,r:fifo::Return)->bool {
    match r {
        fifo::Return::Ordinary(n)=>match fifo::effective(q,n) {
            fifo::Probe::Poll=>true,
            fifo::Probe::Read(cap)=>cap>0 && (!s.appended || pos==b.len()),
            fifo::Probe::Count=>false,
        },
        _=>false,
    }
}
// Compare the two-close model with actual live references at the same
// kernel observation, holding the bytes, metadata and syscall result fixed.
pub proof fn descriptor_probe<H>(initial:Set<nat>,w:nat,g:nat,events:Seq<PipeChange>,state:Writers,
    pos:nat,body:Seq<u8>,q:fifo::Probe,result:fifo::Return,metadata:H)
    requires w!=g,initial.contains(w),!initial.contains(g),pos<=body.len(),
        forall|i:int| 0<=i<events.len() ==> preserves_ends(#[trigger] events[i],w,g),
        state.stage.closed==events.contains(PipeChange::CloseStage),
        (state.guard_retired || state.guard_dropped)==events.contains(PipeChange::CloseGuard),
    ensures ({
        let live=references(assign(initial,g,initial.contains(w)),w,g,events);
        let model=sampled_pipe(state);
        let actual=fifo::Snapshot{closed:live==Set::<nat>::empty(),..model};
        let m=fifo::row(fifo::Step{metadata,result,pipe:model},pos,body,q);
        let a=fifo::row(fifo::Step{metadata,result,pipe:actual},pos,body,q);
        let exposed=samples_hangup(model,pos,body,q,result);
        &&& (a!=m)==(exposed && model.closed && live.remove(w).remove(g)!=Set::<nat>::empty())
        &&& fifo::consumed(a.1)==fifo::consumed(m.1)
        &&& (a.1==Some(fifo::Reply::Eof))==(live==Set::<nat>::empty() &&
            (!model.appended || pos==body.len()) &&
            (result matches fifo::Return::Ordinary(n) && (fifo::effective(q,n) matches fifo::Probe::Read(cap) && cap>0)))
        &&& a.1==Some(fifo::Reply::Eof) ==> state.stage.closed && (state.guard_retired || state.guard_dropped)
            && live.remove(w).remove(g)==Set::<nat>::empty()
    })
{
    descriptor_hangup(initial,w,g,events,state);
    let live=references(assign(initial,g,initial.contains(w)),w,g,events);
    let model=sampled_pipe(state);
    let actual=fifo::Snapshot{closed:live==Set::<nat>::empty(),..model};
    if let fifo::Return::Ordinary(n)=result {
        fifo::same_body_probe_difference(actual,model,pos,body,fifo::effective(q,n));
    }
}
}

verus! {
#[verifier::reject_recursive_types(H)]
pub struct PipeHistory<H> {
    pub initial:Set<nat>,pub writer:nat,pub guard:nat,
    pub changes:spec_fn(fifo::History<H>)->Seq<PipeChange>,
}
pub open spec fn live_at<H>(p:PipeHistory<H>,h:fifo::History<H>)->Set<nat> {
    references(assign(p.initial,p.guard,p.initial.contains(p.writer)),p.writer,p.guard,(p.changes)(h))
}
pub open spec fn descriptor_driver<H>(a:Arm<H>,p:PipeHistory<H>)->fifo::Driver<H> {
    |h:fifo::History<H>|{
        let step=driver(a)(h);
        fifo::Step{pipe:fifo::Snapshot{closed:live_at(p,h)==Set::<nat>::empty(),..step.pipe},..step}
    }
}

// Inspect only the common history up to the first exposed ownership
// difference. None records a missing descriptor premise on a reached cut.
pub open spec fn ownership_exposure<H>(a:Arm<H>,p:PipeHistory<H>,h:fifo::History<H>,pos:nat,
    fuel:nat,reader:fifo::Reader<H>)->Option<bool> decreases fuel
{
    if fuel==0 || reader(h).is_none() {Some(false)} else {
        let cut=(a.cut)(h);let state=writers(cut.cuts,a.times,a.body);let q=reader(h).unwrap();
        let e=(p.changes)(h);
        if !(forall|i:int| 0<=i<e.len() ==> preserves_ends(#[trigger] e[i],p.writer,p.guard))
            || state.stage.closed!=e.contains(PipeChange::CloseStage)
            || (state.guard_retired || state.guard_dropped)!=e.contains(PipeChange::CloseGuard) {None}
        else if last_closed(state) && live_at(p,h).remove(p.writer).remove(p.guard)!=Set::<nat>::empty() &&
            samples_hangup(sampled_pipe(state),pos,a.body,q,cut.result) {Some(true)}
        else {
            let row=fifo::row(driver(a)(h),pos,a.body,q);
            ownership_exposure(a,p,h.push(row),pos+fifo::consumed(row.1),(fuel-1) as nat,reader)
        }
    }
}

pub proof fn stopped_ownership<H>(a:Arm<H>,p:PipeHistory<H>,h:fifo::History<H>,pos:nat,
    fuel:nat,reader:fifo::Reader<H>)
    requires p.writer!=p.guard,p.initial.contains(p.writer),!p.initial.contains(p.guard),pos<=a.body.len(),
    ensures ownership_exposure(a,p,h,pos,fuel,reader) matches Some(exposed) ==> exposed==
        (fifo::transcript(h,pos,a.body,fuel,reader,driver(a)) !=
         fifo::transcript(h,pos,a.body,fuel,reader,descriptor_driver(a,p))),
    decreases fuel,
{
    if fuel>0 && reader(h).is_some() && ownership_exposure(a,p,h,pos,fuel,reader).is_some() {
        let cut=(a.cut)(h);let state=writers(cut.cuts,a.times,a.body);let q=reader(h).unwrap();
        descriptor_probe(p.initial,p.writer,p.guard,(p.changes)(h),state,pos,a.body,q,cut.result,cut.metadata);
        let row=fifo::row(driver(a)(h),pos,a.body,q);
        let other=fifo::row(descriptor_driver(a,p)(h),pos,a.body,q);
        let l=fifo::transcript(h,pos,a.body,fuel,reader,driver(a));
        let r=fifo::transcript(h,pos,a.body,fuel,reader,descriptor_driver(a,p));
        assert(l[0]==row && r[0]==other);
        if row==other {
            same_sample(a,a,h,pos,q);
            let n=(fuel-1) as nat;let next=h.push(row);let cursor=pos+fifo::consumed(row.1);
            stopped_ownership(a,p,next,cursor,n,reader);
            assert(l.drop_first() =~= fifo::transcript(next,cursor,a.body,n,reader,driver(a)));
            assert(r.drop_first() =~= fifo::transcript(next,cursor,a.body,n,reader,descriptor_driver(a,p)));
            if l.drop_first()==r.drop_first() {assert(l =~= r);}
        }
    }
}
}

verus! {
pub open spec fn checked_ownership<H>(a:Arm<H>,p:PipeHistory<H>,fuel:nat,reader:fifo::Reader<H>)->bool {
    p.writer!=p.guard && p.initial.contains(p.writer) && !p.initial.contains(p.guard) &&
        ownership_exposure(a,p,Seq::empty(),0,fuel,reader)==Some(false)
}

// For equal released bytes and observation budgets, compare each actual
// descriptor history directly, even when both differ from the two-close model.
pub open spec fn shared_body_match<H>(a:Arm<H>,b:Arm<H>,pa:PipeHistory<H>,pb:PipeHistory<H>,
    left:nat,right:nat,reader:fifo::Reader<H>)->bool {
    a.body==b.body && left==right &&
        !fifo::sampled(Seq::empty(),0,a.body,left,reader,descriptor_driver(a,pa),descriptor_driver(b,pb))
}

// Both recipient tests operate on the executions with actual descriptor
// references. Pairing credits only the stated observations of each supplied history.
pub proof fn descriptor_test_bound<H,C>(na:nat,nb:nat,m:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,
    weights:spec_fn(nat)->real,li:spec_fn(nat)->nat,ri:spec_fn(nat)->nat,
    a:spec_fn(nat)->Arm<H>,b:spec_fn(nat)->Arm<H>,la:spec_fn(nat)->PipeHistory<H>,rb:spec_fn(nat)->PipeHistory<H>,
    lc:spec_fn(nat)->C,rc:spec_fn(nat)->C,reader:spec_fn(C)->fifo::Reader<H>,
    lf:spec_fn(nat)->nat,rf:spec_fn(nat)->nat,test:spec_fn(C,fifo::History<H>)->bool)
    requires crate::read_risk::sum(na,p)==1real,crate::read_risk::sum(nb,q)==1real,
        forall|i:nat|i<na ==> crate::read_risk::projected_mass(m,weights,li,i)<=#[trigger] p(i),
        forall|i:nat|i<nb ==> crate::read_risk::projected_mass(m,weights,ri,i)<=#[trigger] q(i),
        forall|i:nat|i<m ==> #[trigger] weights(i)>=0real && li(i)<na && ri(i)<nb,
    ensures ({
        let h=Seq::empty();
        let x=|i:nat|if test(lc(i),fifo::transcript(h,0,a(i).body,lf(i),reader(lc(i)),descriptor_driver(a(i),la(i)))) {1real} else {0real};
        let y=|i:nat|if test(rc(i),fifo::transcript(h,0,b(i).body,rf(i),reader(rc(i)),descriptor_driver(b(i),rb(i)))) {1real} else {0real};
        let good=|k:nat|{let i=li(k);let j=ri(k);lc(i)==rc(j) &&
            (shared_body_match(a(i),b(j),la(i),rb(j),lf(i),rf(j),reader(lc(i))) ||
             (checked_ownership(a(i),la(i),lf(i),reader(lc(i))) &&
              checked_ownership(b(j),rb(j),rf(j),reader(rc(j))) &&
              first_mismatch(a(i),b(j),h,0,lf(i),rf(j),reader(lc(i))).is_none()))};
        let gap=crate::read_risk::avg(na,p,x)-crate::read_risk::avg(nb,q,y);
        let limit=1real-crate::read_risk::avg(m,weights,|k:nat|if good(k) {1real} else {0real});
        -limit<=gap<=limit
    })
{
    let h=Seq::empty();
    let x=|i:nat|if test(lc(i),fifo::transcript(h,0,a(i).body,lf(i),reader(lc(i)),descriptor_driver(a(i),la(i)))) {1real} else {0real};
    let y=|j:nat|if test(rc(j),fifo::transcript(h,0,b(j).body,rf(j),reader(rc(j)),descriptor_driver(b(j),rb(j)))) {1real} else {0real};
    let good=|k:nat|{let i=li(k);let j=ri(k);lc(i)==rc(j) &&
        (shared_body_match(a(i),b(j),la(i),rb(j),lf(i),rf(j),reader(lc(i))) ||
         (checked_ownership(a(i),la(i),lf(i),reader(lc(i))) &&
          checked_ownership(b(j),rb(j),rf(j),reader(rc(j))) &&
          first_mismatch(a(i),b(j),h,0,lf(i),rf(j),reader(lc(i))).is_none()))};
    let cost=|k:nat|if good(k) {0real} else {1real};
    assert forall|k:nat|k<m implies #[trigger] weights(k)>=0real && li(k)<na && ri(k)<nb &&
        -cost(k)<=x(li(k))-y(ri(k))<=cost(k) by {
        let i=li(k);let j=ri(k);
        if good(k) && shared_body_match(a(i),b(j),la(i),rb(j),lf(i),rf(j),reader(lc(i))) {
            fifo::stopped_at_cursor(h,0,a(i).body,lf(i),reader(lc(i)),descriptor_driver(a(i),la(i)),descriptor_driver(b(j),rb(j)));
        } else if good(k) {
            stopped_ownership(a(i),la(i),h,0,lf(i),reader(lc(i)));
            stopped_ownership(b(j),rb(j),h,0,rf(j),reader(rc(j)));
            stopped_staged_reader(a(i),b(j),h,0,lf(i),rf(j),reader(lc(i)));
        }
    }
    crate::read_risk::transport_bound(na,nb,m,p,q,weights,li,ri,x,y,cost);
    assert((|k:nat|1real-cost(k)) =~= (|k:nat|if good(k) {1real} else {0real}));
}
}

verus! {
// One stage timer in the receipt's shared lock. Arm counts here exclude
// creation's capture-deadline arm. Drop permanently ends this registration.
pub enum TimerAction { Register, Install(nat,bool), Detach }
pub enum Registration { New, Attached, Dropped }
pub struct ReceiptTimer {
    pub registration:Registration, pub receipt:Option<(nat,bool)>, pub target:nat, pub rearms:nat,
}
pub open spec fn receipt_target(receipt:Option<(nat,bool)>,limit:nat,delay:nat,floor:nat)->nat {
    match receipt { Some((t,_)) if t+delay<limit && floor<limit =>
        if t+delay<floor {floor} else {t+delay}, _=>limit }
}
pub open spec fn timer_step(s:ReceiptTimer,op:TimerAction,limit:nat,delay:nat,floor:nat)->ReceiptTimer {
    match op {
        TimerAction::Register if s.registration is New => ReceiptTimer{
            registration:Registration::Attached, target:receipt_target(s.receipt,limit,delay,floor),
            rearms:if s.receipt.is_some() {s.rearms+1} else {s.rearms}, ..s},
        TimerAction::Install(t,bit) if s.receipt.is_none() => {
            let receipt=Some((t,bit)); let armed=s.registration is Attached;
            ReceiptTimer{receipt,target:if armed {receipt_target(receipt,limit,delay,floor)} else {s.target},
                rearms:if armed {s.rearms+1} else {s.rearms}, ..s}
        },
        TimerAction::Detach => ReceiptTimer{registration:Registration::Dropped,..s},
        _=>s,
    }
}
pub open spec fn receipt_timer(ops:Seq<TimerAction>,limit:nat,delay:nat,floor:nat)->ReceiptTimer decreases ops.len() {
    if ops.len()==0 {ReceiptTimer{registration:Registration::New,receipt:None,target:limit,rearms:0}}
    else {timer_step(receipt_timer(ops.drop_last(),limit,delay,floor),ops.last(),limit,delay,floor)}
}
pub proof fn receipt_timer_gate(ops:Seq<TimerAction>,limit:nat,c:Times,w:State,at:nat,floor:nat)
    ensures ({
        let s=receipt_timer(ops,limit,c.delay,floor);
        &&& s.rearms<=1
        &&& s.registration is New ==> s.rearms==0
        &&& s.receipt.is_none() ==> s.rearms==0
        &&& s.registration is Attached ==> s.target==receipt_target(s.receipt,limit,c.delay,floor) &&
            (s.rearms==1)==s.receipt.is_some()
        &&& s.registration is Attached && at<limit && w.receipt==s.receipt && w.installed==s.receipt.is_some()
            ==> ({
                &&& (s.target<=at)==(floor<=at && (s.receipt matches Some((t,_)) && t+c.delay<=at))
                &&& (floor<=at && gate(w,c,at))==(c.target<=at && s.target<=at)
            })
    }), decreases ops.len(),
{
    if ops.len()>0 {receipt_timer_gate(ops.drop_last(),limit,c,w,at,floor);}
}
// Once a stage timer has woken before its deadline, installation is already
// complete. Later operations cannot replace that receipt, even if a detach
// or another attempted install interleaves with the post-lock clock read.
pub proof fn frozen_receipt_suffix(ops:Seq<TimerAction>,tail:Seq<TimerAction>,limit:nat,delay:nat,floor:nat)
    requires receipt_timer(ops,limit,delay,floor).receipt.is_some(),
    ensures receipt_timer(ops+tail,limit,delay,floor).receipt==receipt_timer(ops,limit,delay,floor).receipt,
    decreases tail.len(),
{
    if tail.len()==0 {assert(ops+tail =~= ops);} else {
        frozen_receipt_suffix(ops,tail.drop_last(),limit,delay,floor);
        assert((ops+tail).drop_last() =~= ops+tail.drop_last());
        assert((ops+tail).last()==tail.last());
    }
}

pub proof fn sampled_receipt_gate(ops:Seq<TimerAction>,tail:Seq<TimerAction>,limit:nat,c:Times,w:State,
    wake:nat,checked:nat)
    requires wake<=checked, receipt_timer(ops,limit,c.delay,c.target).registration is Attached,
        receipt_timer(ops,limit,c.delay,c.target).target<=wake,
    ensures ({
        let before=receipt_timer(ops,limit,c.delay,c.target);
        let after=receipt_timer(ops+tail,limit,c.delay,c.target);
        let visible=before.receipt matches Some((t,_)) && t+c.delay<=checked;
        &&& (visible && c.target<=checked && checked<limit)==(checked<limit)
        &&& checked<limit ==> before.receipt.is_some() && after.receipt==before.receipt &&
            c.target<=wake && before.receipt.unwrap().0+c.delay<=wake
    })
{
    receipt_timer_gate(ops,limit,c,w,wake,c.target);
    if checked<limit {
        assert(receipt_timer(ops,limit,c.delay,c.target).receipt.is_some());
        frozen_receipt_suffix(ops,tail,limit,c.delay,c.target);
    }
}

}

verus! {

// A return from the enrolled child's wait carries its actual exit code.
// All other events use the original stopped pipe semantics.
pub enum JoinedStep { SenderExit(int), Pipe(Step) }
pub struct JoinedState { pub sender_ok:bool, pub pipe:State }

pub open spec fn joined_run(events:Seq<JoinedStep>, target:nat, delay:nat, body:Seq<u8>)
    -> JoinedState decreases events.len()
{
    if events.len()==0 {
        JoinedState{sender_ok:false,pipe:run(Seq::empty(),target,delay,body)}
    } else {
        let prev=joined_run(events.drop_last(),target,delay,body);
        match events.last() {
            JoinedStep::SenderExit(code)=>JoinedState{sender_ok:prev.sender_ok || code==0,..prev},
            JoinedStep::Pipe(step)=>{
                let gated=match step.action {
                    Action::Write(ok)=>Step{at:step.at,action:Action::Write(ok && prev.sender_ok)},
                    _=>step,
                };
                JoinedState{pipe:advance(prev.pipe,gated,target,delay,body),..prev}
            }
        }
    }
}

pub proof fn joined_write_requires_exit(events:Seq<JoinedStep>,target:nat,delay:nat,body:Seq<u8>)
    ensures ({
        let s=joined_run(events,target,delay,body);
        &&& s.sender_ok == events.contains(JoinedStep::SenderExit(0))
        &&& s.pipe.write_time.is_some() ==> s.sender_ok
    }),
    decreases events.len(),
{
    if events.len()>0 {
        let prior=events.drop_last();
        joined_write_requires_exit(prior,target,delay,body);
        assert(events =~= prior.push(events.last()));
    }
}

}

verus! {

// Refine the staged writer and its independent retirement guard together.
// Failed publication and teardown can still close the pipe before sender exit.
pub enum JoinedWriterCut { SenderExit(int), Writer(WriterCut) }
pub struct JoinedWriters { pub sender_ok:bool, pub cuts:Seq<WriterCut> }

pub open spec fn joined_writer_cuts(events:Seq<JoinedWriterCut>)->JoinedWriters
    decreases events.len()
{
    if events.len()==0 { JoinedWriters{sender_ok:false,cuts:Seq::empty()} }
    else {
        let prior=joined_writer_cuts(events.drop_last());
        match events.last() {
            JoinedWriterCut::SenderExit(code)=>JoinedWriters{sender_ok:prior.sender_ok || code==0,..prior},
            JoinedWriterCut::Writer(cut)=>{
                let event=match cut.event {
                    WriterEvent::Write(ok)=>WriterEvent::Write(ok && prior.sender_ok),
                    WriterEvent::FinishStage if !prior.sender_ok=>WriterEvent::Other,
                    event=>event,
                };
                JoinedWriters{cuts:prior.cuts.push(WriterCut{at:cut.at,event}),..prior}
            }
        }
    }
}

pub proof fn joined_guard_stop(events:Seq<JoinedWriterCut>,c:Times,b:Seq<u8>)
    ensures ({
        let j=joined_writer_cuts(events);
        let w=writers(j.cuts,c,b);
        &&& j.sender_ok==events.contains(JoinedWriterCut::SenderExit(0))
        &&& !j.sender_ok ==> w.stage.write_time.is_none()
        &&& !j.sender_ok && w.stage.closed ==> w.stage_aborted
        &&& !j.sender_ok && last_closed(w) ==> w.stage_aborted && (w.guard_retired || w.guard_dropped)
        &&& !j.sender_ok && last_closed(w) && w.stage.now<c.retirement ==> w.guard_dropped
    }),
    decreases events.len(),
{
    let j=joined_writer_cuts(events);
    before_gate(j.cuts,c,b);
    if events.len()>0 {
        let p=events.drop_last();
        joined_guard_stop(p,c,b);
        assert(events =~= p.push(events.last()));
        if let JoinedWriterCut::Writer(_) = events.last() {
            assert(j.cuts.drop_last() =~= joined_writer_cuts(p).cuts);
        }
    }
}

// The closed bit at an ordinary recipient probe is supplied by every live
// reference, including copies outside the stage and guard.
pub proof fn joined_descriptor_eof<H>(history:Seq<JoinedWriterCut>,c:Times,b:Seq<u8>,
    initial:Set<nat>,stage:nat,guard:nat,fds:Seq<PipeChange>,pos:nat,
    q:fifo::Probe,r:fifo::Return,metadata:H)
    requires stage!=guard,initial.contains(stage),!initial.contains(guard),pos<=b.len(),
        forall|i:int|0<=i<fds.len() ==> preserves_ends(#[trigger] fds[i],stage,guard),
        ({
            let w=writers(joined_writer_cuts(history).cuts,c,b);
            &&& w.stage.closed==fds.contains(PipeChange::CloseStage)
            &&& (w.guard_retired || w.guard_dropped)==fds.contains(PipeChange::CloseGuard)
        }),
    ensures ({
        let w=writers(joined_writer_cuts(history).cuts,c,b);
        let live=references(initial.insert(guard),stage,guard,fds);
        let pipe=fifo::Snapshot{closed:live==Set::<nat>::empty(),..sampled_pipe(w)};
        let reply=fifo::row(fifo::Step{metadata,result:r,pipe},pos,b,q).1;
        !history.contains(JoinedWriterCut::SenderExit(0)) && reply==Some(fifo::Reply::Eof)
            ==> w.stage_aborted && (w.guard_retired || w.guard_dropped)
                && (w.stage.now<c.retirement ==> w.guard_dropped)
                && live==Set::<nat>::empty()
    })
{
    let w=writers(joined_writer_cuts(history).cuts,c,b);
    joined_guard_stop(history,c,b);
    descriptor_probe(initial,stage,guard,fds,w,pos,b,q,r,metadata);
}

}

verus! {
// Orderly cancellation releases the payload writer immediately and leaves
// the guard worker on its originally armed timer. Fatal loss of the worker
// or a failed timer is represented by the unrestricted writer model.
pub open spec fn retained_guard_cuts(cuts:Seq<WriterCut>,deadline:nat)->Seq<WriterCut>
    decreases cuts.len()
{
    if cuts.len()==0 {seq![]}
    else {
        let cut=cuts.last();
        let event=if cut.at<deadline && cut.event is TeardownGuard {WriterEvent::Other} else {cut.event};
        retained_guard_cuts(cuts.drop_last(),deadline).push(WriterCut{at:cut.at,event})
    }
}

pub proof fn retained_guard_deadline(cuts:Seq<WriterCut>,c:Times,b:Seq<u8>)
    ensures ({
        let w=writers(retained_guard_cuts(cuts,c.retirement),c,b);
        (w.guard_retired || w.guard_dropped) ==> c.retirement<=w.stage.now
    }),
    decreases cuts.len(),
{
    if cuts.len()>0 {
        let p=cuts.drop_last();
        retained_guard_deadline(p,c,b);
        let filtered=retained_guard_cuts(cuts,c.retirement);
        assert(filtered.drop_last() =~= retained_guard_cuts(p,c.retirement));
    }
}

pub proof fn retained_descriptor_eof<H>(history:Seq<JoinedWriterCut>,c:Times,b:Seq<u8>,
    initial:Set<nat>,stage:nat,guard:nat,fds:Seq<PipeChange>,pos:nat,
    q:fifo::Probe,r:fifo::Return,metadata:H)
    requires stage!=guard,initial.contains(stage),!initial.contains(guard),pos<=b.len(),
        forall|i:int|0<=i<fds.len() ==> preserves_ends(#[trigger] fds[i],stage,guard),
        ({
            let w=writers(retained_guard_cuts(joined_writer_cuts(history).cuts,c.retirement),c,b);
            &&& w.stage.closed==fds.contains(PipeChange::CloseStage)
            &&& (w.guard_retired || w.guard_dropped)==fds.contains(PipeChange::CloseGuard)
        }),
    ensures ({
        let w=writers(retained_guard_cuts(joined_writer_cuts(history).cuts,c.retirement),c,b);
        let live=references(initial.insert(guard),stage,guard,fds);
        let pipe=fifo::Snapshot{closed:live==Set::<nat>::empty(),..sampled_pipe(w)};
        let reply=fifo::row(fifo::Step{metadata,result:r,pipe},pos,b,q).1;
        reply==Some(fifo::Reply::Eof) ==> c.retirement<=w.stage.now
    })
{
    let cuts=joined_writer_cuts(history).cuts;
    let w=writers(retained_guard_cuts(cuts,c.retirement),c,b);
    retained_guard_deadline(cuts,c,b);
    descriptor_probe(initial,stage,guard,fds,w,pos,b,q,r,metadata);
}

// A zero receipt or empty body extends the empty, open-pipe interval past
// gate eligibility. The private body is only a proof premise.
pub open spec fn unreleased(s:State,c:Times,at:nat,b:Seq<u8>)->bool {
    !gate(s,c,at) || (s.receipt matches Some((_,false))) || b.len()==0
}
pub proof fn retained_early_reply<H>(cuts:Seq<WriterCut>,c:Times,b:Seq<u8>,
    initial:Set<nat>,stage:nat,guard:nat,fds:Seq<PipeChange>,q:fifo::Probe,r:fifo::Return,metadata:H)
    requires stage!=guard,initial.contains(stage),!initial.contains(guard),
        forall|i:int|0<=i<fds.len() ==> preserves_ends(#[trigger] fds[i],stage,guard),
        ({
            let w=writers(retained_guard_cuts(cuts,c.retirement),c,b);
            &&& w.stage.now<c.retirement && unreleased(w.stage,c,w.stage.now,b)
            &&& w.stage.closed==fds.contains(PipeChange::CloseStage)
            &&& (w.guard_retired || w.guard_dropped)==fds.contains(PipeChange::CloseGuard)
        }),
    ensures ({
        let w=writers(retained_guard_cuts(cuts,c.retirement),c,b);
        let live=references(initial.insert(guard),stage,guard,fds);
        let pipe=fifo::Snapshot{closed:live==Set::<nat>::empty(),..sampled_pipe(w)};
        fifo::row(fifo::Step{metadata,result:r,pipe},0,b,q)==(metadata,empty_reply(q,r,false))
    })
{
    let filtered=retained_guard_cuts(cuts,c.retirement);
    let w=writers(filtered,c,b);
    retained_guard_deadline(cuts,c,b);
    before_gate(filtered,c,b);
    if let fifo::Return::Ordinary(n)=r {
        let effective=fifo::effective(q,n);
        let empty=fifo::Snapshot{owner:seq![],appended:false,closed:false};
        fifo::same_body_probe_difference(sampled_pipe(w),empty,0,b,effective);
        if let fifo::Probe::Read(k)=effective {
            if k==0 {assert(b.subrange(0,0) =~= Seq::<u8>::empty());}
        }
    }
    descriptor_probe(initial,stage,guard,fds,w,0,b,q,r,metadata);
}

}

verus! {
pub open spec fn retained_arm<H>(a:Arm<H>)->Arm<H> {
    Arm{cut:|h:fifo::History<H>|{
        let cut=(a.cut)(h);
        ProbeCut{cuts:retained_guard_cuts(cut.cuts,a.times.retirement),..cut}
    },..a}
}

// The pipe-response simulator consumes one externally supplied metadata and
// syscall-result pair per probe. Generating that external law is separate.
pub open spec fn empty_driver<H>(schedule:spec_fn(nat)->(H,fifo::Return))->fifo::Driver<H> {
    |h:fifo::History<H>|{
        let (metadata,result)=schedule(h.len());
        fifo::Step{metadata,result,pipe:fifo::Snapshot{owner:seq![],appended:false,closed:false}}
    }
}

pub open spec fn retained_prefix<H>(a:Arm<H>,p:PipeHistory<H>,h:fifo::History<H>,fuel:nat,
    reader:fifo::Reader<H>,schedule:spec_fn(nat)->(H,fifo::Return))->bool decreases fuel
{
    if fuel==0 || reader(h).is_none() {true} else {
        let cut=(a.cut)(h);
        let w=writers(retained_guard_cuts(cut.cuts,a.times.retirement),a.times,a.body);
        let fds=(p.changes)(h);
        let row=fifo::row(empty_driver(schedule)(h),0,seq![],reader(h).unwrap());
        &&& (cut.metadata,cut.result)==schedule(h.len())
        &&& w.stage.now<=cut.at<a.times.retirement && unreleased(w.stage,a.times,cut.at,a.body)
        &&& forall|i:int|0<=i<fds.len() ==> preserves_ends(#[trigger] fds[i],p.writer,p.guard)
        &&& w.stage.closed==fds.contains(PipeChange::CloseStage)
        &&& (w.guard_retired || w.guard_dropped)==fds.contains(PipeChange::CloseGuard)
        &&& retained_prefix(a,p,h.push(row),(fuel-1) as nat,reader,schedule)
    }
}

pub proof fn stopped_retained_prefix<H>(a:Arm<H>,p:PipeHistory<H>,h:fifo::History<H>,fuel:nat,
    reader:fifo::Reader<H>,schedule:spec_fn(nat)->(H,fifo::Return))
    requires p.writer!=p.guard,p.initial.contains(p.writer),!p.initial.contains(p.guard),
        retained_prefix(a,p,h,fuel,reader,schedule),
    ensures fifo::transcript(h,0,a.body,fuel,reader,descriptor_driver(retained_arm(a),p))
        ==fifo::transcript(h,0,seq![],fuel,reader,empty_driver(schedule)),
    decreases fuel,
{
    if fuel>0 && reader(h).is_some() {
        let cut=(a.cut)(h);let q=reader(h).unwrap();
        retained_early_reply(cut.cuts,a.times,a.body,p.initial,p.writer,p.guard,(p.changes)(h),q,cut.result,cut.metadata);
        let row=fifo::row(empty_driver(schedule)(h),0,seq![],q);
        if let fifo::Return::Ordinary(n)=cut.result {
            if let fifo::Probe::Read(k)=fifo::effective(q,n) {
                if k==0 {assert(Seq::<u8>::empty().subrange(0,0) =~= Seq::<u8>::empty());}
            }
        }
        assert(row==(cut.metadata,empty_reply(q,cut.result,false)));
        assert(fifo::consumed(row.1)==0);
        stopped_retained_prefix(a,p,h.push(row),(fuel-1) as nat,reader,schedule);
    }
}

}

verus! {
// At a fork with a separate descriptor table before pipe2, the child's
// snapshot contains no write reference to the future pipe. Copies and
// closes in that table cannot introduce one. A subsequent external
// transfer into the child is an explicit positive binding.
pub proof fn postfork_references(stage:nat,guard:nat,child:Seq<PipeChange>)
    requires forall|i:int|0<=i<child.len() ==> !(#[trigger] child[i] matches PipeChange::Bind(_,true)),
    ensures references(Set::empty(),stage,guard,child)==Set::<nat>::empty(),
    decreases child.len(),
{
    if child.len()>0 {
        let prior=child.drop_last();
        assert forall|i:int|0<=i<prior.len() implies !(#[trigger] prior[i] matches PipeChange::Bind(_,true)) by {
            assert(prior[i]==child[i]);
        }
        postfork_references(stage,guard,prior);
        assert(!(child.last() matches PipeChange::Bind(_,true)));
        assert(references(Set::empty(),stage,guard,child) =~= Set::<nat>::empty());
    }
}

}

verus! {
// Once the payload is withheld, a guard-only responder may still close too
// early: the payload writer or an untracked reference can survive retirement.
// Charge only a probe capable of observing that discrepancy.
pub proof fn withheld_guard_row<H>(w:Writers,b:Seq<u8>,q:fifo::Probe,r:fifo::Return,metadata:H,
    initial:Set<nat>,stage:nat,guard:nat,fds:Seq<PipeChange>)
    requires stage!=guard,initial.contains(stage),!initial.contains(guard),
        w.stage.write_time.is_none() || b.len()==0,
        forall|i:int|0<=i<fds.len() ==> preserves_ends(#[trigger] fds[i],stage,guard),
        w.stage.closed==fds.contains(PipeChange::CloseStage),
        (w.guard_retired || w.guard_dropped)==fds.contains(PipeChange::CloseGuard),
    ensures ({
        let live=references(initial.insert(guard),stage,guard,fds);
        let pipe=fifo::Snapshot{closed:live==Set::<nat>::empty(),..sampled_pipe(w)};
        let actual=fifo::row(fifo::Step{metadata,result:r,pipe},0,b,q);
        let released=w.guard_retired || w.guard_dropped;
        let expected=(metadata,empty_reply(q,r,released));
        let extra=live.remove(stage).remove(guard)!=Set::<nat>::empty();
        &&& (actual!=expected)==(closure_sensitive(q,r) && released && (!w.stage.closed || extra))
        &&& fifo::consumed(actual.1)==0
    })
{
    descriptor_hangup(initial,stage,guard,fds,w);
    let live=references(initial.insert(guard),stage,guard,fds);
    let pipe=fifo::Snapshot{closed:live==Set::<nat>::empty(),..sampled_pipe(w)};
    let released=w.guard_retired || w.guard_dropped;
    let simulated=fifo::Snapshot{owner:seq![],appended:false,closed:released};
    if let fifo::Return::Ordinary(n)=r {
        let eff=fifo::effective(q,n);
        fifo::same_body_probe_difference(pipe,simulated,0,b,eff);
        if let fifo::Probe::Read(k)=eff {
            if k==0 {assert(b.subrange(0,0) =~= Seq::<u8>::empty());}
        }
    }
}

}

verus! {
pub open spec fn guard_driver<H>(schedule:spec_fn(nat)->(H,fifo::Return,bool))->fifo::Driver<H> {
    |h:fifo::History<H>|{
        let (metadata,result,closed)=schedule(h.len());
        fifo::Step{metadata,result,pipe:fifo::Snapshot{owner:seq![],appended:false,closed}}
    }
}

// None identifies an uncertified cut. On certified cuts, false identifies
// the first poll or positive-capacity read that exposes a surviving writer.
pub open spec fn compare_withheld_guard<H>(a:Arm<H>,p:PipeHistory<H>,h:fifo::History<H>,fuel:nat,
    reader:fifo::Reader<H>,schedule:spec_fn(nat)->(H,fifo::Return,bool))->Option<bool> decreases fuel
{
    if fuel==0 || reader(h).is_none() {Some(true)} else {
        let cut=(a.cut)(h);let w=writers(cut.cuts,a.times,a.body);let fds=(p.changes)(h);
        let q=reader(h).unwrap();let released=w.guard_retired || w.guard_dropped;
        if (cut.metadata,cut.result,released)!=schedule(h.len())
            || (w.stage.write_time.is_some() && a.body.len()>0)
            || !(forall|i:int|0<=i<fds.len() ==> preserves_ends(#[trigger] fds[i],p.writer,p.guard))
            || w.stage.closed!=fds.contains(PipeChange::CloseStage)
            || released!=fds.contains(PipeChange::CloseGuard) {None}
        else if closure_sensitive(q,cut.result) && released && (!w.stage.closed ||
            live_at(p,h).remove(p.writer).remove(p.guard)!=Set::<nat>::empty()) {Some(false)}
        else {
            let row=fifo::row(guard_driver(schedule)(h),0,seq![],q);
            compare_withheld_guard(a,p,h.push(row),(fuel-1) as nat,reader,schedule)
        }
    }
}

pub proof fn stopped_withheld_guard<H>(a:Arm<H>,p:PipeHistory<H>,h:fifo::History<H>,fuel:nat,
    reader:fifo::Reader<H>,schedule:spec_fn(nat)->(H,fifo::Return,bool))
    requires p.writer!=p.guard,p.initial.contains(p.writer),!p.initial.contains(p.guard),
    ensures compare_withheld_guard(a,p,h,fuel,reader,schedule) matches Some(equal) ==> equal==
        (fifo::transcript(h,0,a.body,fuel,reader,descriptor_driver(a,p))==
         fifo::transcript(h,0,seq![],fuel,reader,guard_driver(schedule))),
    decreases fuel,
{
    if fuel>0 && reader(h).is_some() && compare_withheld_guard(a,p,h,fuel,reader,schedule).is_some() {
        let cut=(a.cut)(h);let w=writers(cut.cuts,a.times,a.body);let q=reader(h).unwrap();
        withheld_guard_row(w,a.body,q,cut.result,cut.metadata,p.initial,p.writer,p.guard,(p.changes)(h));
        let row=fifo::row(guard_driver(schedule)(h),0,seq![],q);
        if let fifo::Return::Ordinary(n)=cut.result {
            if let fifo::Probe::Read(k)=fifo::effective(q,n) {
                if k==0 {assert(Seq::<u8>::empty().subrange(0,0) =~= Seq::<u8>::empty());}
            }
        }
        assert(row==(cut.metadata,empty_reply(q,cut.result,w.guard_retired || w.guard_dropped)));
        let actual=fifo::row(descriptor_driver(a,p)(h),0,a.body,q);
        let x=fifo::transcript(h,0,a.body,fuel,reader,descriptor_driver(a,p));
        let y=fifo::transcript(h,0,seq![],fuel,reader,guard_driver(schedule));
        assert(x[0]==actual && y[0]==row);
        if actual==row {
            let k=(fuel-1) as nat;
            assert(fifo::consumed(row.1)==0);
            stopped_withheld_guard(a,p,h.push(row),k,reader,schedule);
            assert(x.drop_first() =~= fifo::transcript(h.push(row),0,a.body,k,reader,descriptor_driver(a,p)));
            assert(y.drop_first() =~= fifo::transcript(h.push(row),0,seq![],k,reader,guard_driver(schedule)));
        }
    }
}

}
