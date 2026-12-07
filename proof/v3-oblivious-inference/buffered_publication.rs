//! Public release of a prebuffered bounded answer and finite joint timing laws.
use crate::mailbox_pipe as fifo;
use crate::read_private_prefix::{StageCuts,StageFlags,StageInput,StageKernel,StageState,
    joined_chunks,released_by,stage_driver,stage_input};
use vstd::prelude::*;

verus! {
// One thread drains source reads, then checks the public clock until the
// target has passed. A successful gate is followed by one write attempt.
// Sample and Issue mean actual program opportunities, not timer promises.
pub enum BufferedAction { Input(StageInput), Sample(int), Issue(int), Cancel }
pub enum BufferedState { Source(StageState), Armed(Seq<u8>), Issued(Seq<u8>,int), Stopped }
pub open spec fn buffered_step(s:BufferedState,a:BufferedAction,target:int)->BufferedState {
    match (s,a) {
        (BufferedState::Issued(body,t),_)=>BufferedState::Issued(body,t),
        (_,BufferedAction::Cancel)=>BufferedState::Stopped,
        (BufferedState::Source(input),BufferedAction::Input(part))=>
            BufferedState::Source(stage_input(input,part)),
        (BufferedState::Source(StageState::Complete(body)),BufferedAction::Sample(t)) if target<=t=>
            BufferedState::Armed(body),
        (BufferedState::Armed(body),BufferedAction::Issue(t)) if t>=target=>BufferedState::Issued(body,t),
        (state,_)=>state,
    }
}
pub open spec fn buffered_run(s:BufferedState,h:Seq<BufferedAction>,target:int)->BufferedState
    decreases h.len(),
{
    if h.len()==0 {s} else {buffered_step(buffered_run(s,h.drop_last(),target),h.last(),target)}
}
// Source actions have no remaining influence once the complete immutable
// buffer exists. Retain all stops and actual clock/write opportunities.
pub open spec fn after_buffer(h:Seq<BufferedAction>,target:int)->Seq<BufferedAction> decreases h.len() {
    if h.len()==0 {seq![]} else {
        let p=after_buffer(h.drop_last(),target);
        match h.last() {
            BufferedAction::Input(_)=>p,
            BufferedAction::Sample(t) if t<target=>p,
            BufferedAction::Issue(t) if t<target=>p,
            other=>p.push(other),
        }
    }
}
pub proof fn completed_buffer_schedule(body:Seq<u8>,h:Seq<BufferedAction>,target:int)
    ensures ({
        let initial=BufferedState::Source(StageState::Complete(body));
        let s=buffered_run(initial,h,target);
        &&& s==buffered_run(initial,after_buffer(h,target),target)
        &&& s==initial || s==BufferedState::Armed(body) || (s matches BufferedState::Issued(b,t) && b==body && target<=t) || s==BufferedState::Stopped
    }),
    decreases h.len(),
{
    if h.len()>0 {
        let p=h.drop_last();completed_buffer_schedule(body,p,target);
        let filtered=after_buffer(p,target);
        match h.last() {
            BufferedAction::Input(_)=>{},
            BufferedAction::Sample(t) if t<target=>{},
            BufferedAction::Issue(t) if t<target=>{},
            a=>{assert(filtered.push(a).drop_last() =~= filtered);assert(filtered.push(a).last()==a);}
        }
    }
}
pub proof fn buffered_input_prefix(chunks:Seq<Seq<u8>>,target:int)
    requires forall|i:int|0<=i<chunks.len() ==> (#[trigger] chunks[i]).len()>0,
    ensures ({
        let init=BufferedState::Source(StageState::Pending(seq![]));
        let inputs=Seq::new(chunks.len(),|i:int|BufferedAction::Input(StageInput::Bytes(chunks[i])));
        let bytes=joined_chunks(chunks);
        &&& buffered_run(init,inputs,target)==BufferedState::Source(
            if bytes.len()<=1024 {StageState::Pending(bytes)} else {StageState::Failed})
        &&& buffered_run(init,inputs.push(BufferedAction::Input(StageInput::Eof)),target)==
            BufferedState::Source(if bytes.len()<=1024 {StageState::Complete(bytes)} else {StageState::Failed})
    }),
    decreases chunks.len(),
{
    let inputs=Seq::new(chunks.len(),|i:int|BufferedAction::Input(StageInput::Bytes(chunks[i])));
    if chunks.len()>0 {
        let p=chunks.drop_last();
        assert forall|i:int|0<=i<p.len() implies (#[trigger] p[i]).len()>0 by {assert(p[i]==chunks[i]);}
        buffered_input_prefix(p,target);
        assert(inputs.drop_last() =~= Seq::new(p.len(),|i:int|BufferedAction::Input(StageInput::Bytes(p[i]))));
    }
    assert(inputs.push(BufferedAction::Input(StageInput::Eof)).drop_last() =~= inputs);
}
}

verus! {
pub open spec fn complete_source_prefix(chunks:Seq<Seq<u8>>)->Seq<BufferedAction> {
    Seq::new(chunks.len(),|i:int|BufferedAction::Input(StageInput::Bytes(chunks[i])))
        .push(BufferedAction::Input(StageInput::Eof))
}
pub proof fn buffered_run_join(s:BufferedState,p:Seq<BufferedAction>,h:Seq<BufferedAction>,g:int)
    ensures buffered_run(s,p+h,g)==buffered_run(buffered_run(s,p,g),h,g),
    decreases h.len(),
{
    if h.len()==0 {assert(p+h =~= p);} else {
        buffered_run_join(s,p,h.drop_last(),g);
        assert((p+h).drop_last() =~= p+h.drop_last());
        assert((p+h).last()==h.last());
    }
}
pub proof fn buffered_pair_release(a:Seq<Seq<u8>>,b:Seq<Seq<u8>>,
        left:Seq<BufferedAction>,right:Seq<BufferedAction>,target:int)
    requires forall|i:int|0<=i<a.len() ==> (#[trigger] a[i]).len()>0,
        forall|i:int|0<=i<b.len() ==> (#[trigger] b[i]).len()>0,
        joined_chunks(a)==joined_chunks(b),joined_chunks(a).len()<=1024,
        after_buffer(left,target)==after_buffer(right,target),
    ensures ({
        let start=BufferedState::Source(StageState::Pending(seq![]));
        buffered_run(start,complete_source_prefix(a)+left,target)==
            buffered_run(start,complete_source_prefix(b)+right,target)
    }),
{
    let start=BufferedState::Source(StageState::Pending(seq![]));
    buffered_input_prefix(a,target);buffered_input_prefix(b,target);
    buffered_run_join(start,complete_source_prefix(a),left,target);
    buffered_run_join(start,complete_source_prefix(b),right,target);
    completed_buffer_schedule(joined_chunks(a),left,target);
    completed_buffer_schedule(joined_chunks(b),right,target);
}
}

verus! {
// Only the first eligible write entry before a stop is needed for the
// decision projection. Gate sample times need not agree between arms.
pub open spec fn first_issue(h:Seq<BufferedAction>,target:int,armed:bool)->Option<int>
    decreases h.len(),
{
    if h.len()==0 {None} else {
        let rest=h.drop_first();
        match h[0] {
            BufferedAction::Cancel=>None,
            BufferedAction::Issue(t) if armed && t>=target=>Some(t),
            BufferedAction::Sample(t)=>first_issue(rest,target,armed || t>=target),
            _=>first_issue(rest,target,armed),
        }
    }
}
pub open spec fn decision(s:BufferedState)->Option<(Seq<u8>,int)> {
    match s {BufferedState::Issued(b,t)=>Some((b,t)),_=>None}
}
pub proof fn terminal_buffer(s:BufferedState,h:Seq<BufferedAction>,target:int)
    requires s is Issued || s is Stopped,
    ensures buffered_run(s,h,target)==s,
    decreases h.len(),
{
    if h.len()>0 {terminal_buffer(s,h.drop_last(),target);}
}
pub proof fn buffered_first_issue(body:Seq<u8>,h:Seq<BufferedAction>,target:int,armed:bool)
    ensures ({
        let start=if armed {BufferedState::Armed(body)} else {BufferedState::Source(StageState::Complete(body))};
        decision(buffered_run(start,h,target))==
            match first_issue(h,target,armed) {Some(t)=>Some((body,t)),None=>None}
    }),
    decreases h.len(),
{
    if h.len()>0 {
        let start=if armed {BufferedState::Armed(body)} else {BufferedState::Source(StageState::Complete(body))};
        let head=seq![h[0]];let rest=h.drop_first();
        assert(head+rest =~= h);assert(head.drop_last() =~= Seq::<BufferedAction>::empty());
        assert(head.last()==h[0]);
        buffered_run_join(start,head,rest,target);
        let next=buffered_step(start,h[0],target);
        assert(buffered_run(start,head,target)==next) by {reveal_with_fuel(buffered_run,2);}
        assert(buffered_run(start,h,target)==buffered_run(next,rest,target));
        match h[0] {
            BufferedAction::Cancel=>{
                assert(next==BufferedState::Stopped);
                terminal_buffer(next,rest,target);
            },
            BufferedAction::Issue(t) if armed && t>=target=>{
                assert(next==BufferedState::Issued(body,t));
                terminal_buffer(next,rest,target);
            },
            BufferedAction::Sample(t)=>{
                assert(next==if armed || t>=target {BufferedState::Armed(body)} else {start});
                buffered_first_issue(body,rest,target,armed || t>=target);
            },
            _=>{assert(next==start);buffered_first_issue(body,rest,target,armed);},
        }
    }
}
}

verus! {
// A diagnostic sweep keeps a nonempty answer unread. Each probe returns
// the publication and final-close flags at its actual sample time.
pub open spec fn sweep(c:StageCuts,times:Seq<int>)->Seq<StageFlags> {
    Seq::new(times.len(),|j:int|(released_by(c.0,times[j]),released_by(c.1,times[j])))
}
pub open spec fn on_grid(t:Option<int>,times:Seq<int>)->bool {
    match t {None=>true,Some(v)=>times.contains(v)}
}
pub proof fn separate_release_times(a:Option<int>,b:Option<int>,times:Seq<int>)
    requires on_grid(a,times),on_grid(b,times),a!=b,
    ensures exists|j:int|0<=j<times.len() && released_by(a,#[trigger] times[j])!=released_by(b,times[j]),
{
    let v=match (a,b) {
        (Some(x),Some(y))=>if x<y {x} else {y},
        (Some(x),None)=>x,(None,Some(y))=>y,_=>0int,
    };
    assert(times.contains(v));
    let j=choose|j:int|0<=j<times.len() && times[j]==v;
    assert(released_by(a,times[j])!=released_by(b,times[j]));
}
pub proof fn reconstruct_cuts(a:StageCuts,b:StageCuts,times:Seq<int>)
    requires on_grid(a.0,times),on_grid(a.1,times),on_grid(b.0,times),on_grid(b.1,times),
    ensures (sweep(a,times)==sweep(b,times))==(a==b),
{
    if a!=b {
        let k=if a.0!=b.0 {(a.0,b.0)} else {(a.1,b.1)};
        separate_release_times(k.0,k.1,times);
        let j=choose|j:int|0<=j<times.len() && released_by(k.0,#[trigger] times[j])!=released_by(k.1,times[j]);
        assert(sweep(a,times)[j]!=sweep(b,times)[j]);
    }
}
// Upper bound for an arbitrary adaptive reader. It needs neither a
// complete sampling grid nor a nonempty response. Duplicate support rows
// merely make the overlap conservative.
pub proof fn finite_cut_upper<H>(cuts:Seq<StageCuts>,p:spec_fn(nat)->real,q:spec_fn(nat)->real,
        kernel:spec_fn(StageCuts)->StageKernel<H>,reader:fifo::Reader<H>,body:Seq<u8>,fuel:nat,
        test:spec_fn(fifo::History<H>)->bool)
    requires crate::read_risk::sum(cuts.len(),p)==1real,crate::read_risk::sum(cuts.len(),q)==1real,
    ensures ({
        let n=cuts.len();let tv=1real-crate::read_risk::common_total(n,p,q);
        let observe=|i:nat|test(fifo::transcript(seq![],0,body,fuel,reader,
            stage_driver(cuts[i as int],kernel(cuts[i as int]))));
        let gap=crate::read_risk::event_mass(n,p,observe)-crate::read_risk::event_mass(n,q,observe);
        -tv<=gap<=tv
    }),
{
    let observe=|i:nat|test(fifo::transcript(seq![],0,body,fuel,reader,
        stage_driver(cuts[i as int],kernel(cuts[i as int]))));
    crate::read_risk::test_extreme(cuts.len(),p,q,observe);
}
pub proof fn finite_cut_law<H>(cuts:Seq<StageCuts>,times:Seq<int>,p:spec_fn(nat)->real,q:spec_fn(nat)->real,
        kernel:spec_fn(StageCuts)->StageKernel<H>,reader:fifo::Reader<H>,body:Seq<u8>,fuel:nat,
        test:spec_fn(fifo::History<H>)->bool)
    requires body.len()>0,
        crate::read_risk::sum(cuts.len(),p)==1real,crate::read_risk::sum(cuts.len(),q)==1real,
        forall|i:nat|i<cuts.len() ==> #[trigger] p(i)>=0real && q(i)>=0real,
        forall|i:int|0<=i<cuts.len() ==> on_grid((#[trigger] cuts[i]).0,times) && on_grid(cuts[i].1,times),
        forall|i:int,j:int|0<=i<j<cuts.len() ==> #[trigger] cuts[i]!=#[trigger] cuts[j],
    ensures ({
        let n=cuts.len();
        let observe=|i:nat|test(fifo::transcript(seq![],0,body,fuel,reader,
            stage_driver(cuts[i as int],kernel(cuts[i as int]))));
        let decide=|rows:Seq<StageFlags>|exists|k:nat|k<n && sweep(#[trigger] cuts[k as int],times)==rows && p(k)>q(k);
        let pick=|i:nat|decide(sweep(cuts[i as int],times));
        let tv=1real-crate::read_risk::common_total(n,p,q);
        let gap=crate::read_risk::event_mass(n,p,observe)-crate::read_risk::event_mass(n,q,observe);
        &&& -tv<=gap<=tv
        &&& crate::read_risk::event_mass(n,p,pick)-crate::read_risk::event_mass(n,q,pick)==tv
    }),
{
    let n=cuts.len();
    let observe=|i:nat|test(fifo::transcript(seq![],0,body,fuel,reader,
        stage_driver(cuts[i as int],kernel(cuts[i as int]))));
    let decide=|rows:Seq<StageFlags>|exists|k:nat|k<n && sweep(#[trigger] cuts[k as int],times)==rows && p(k)>q(k);
    let pick=|i:nat|decide(sweep(cuts[i as int],times));
    assert forall|i:nat| i<n implies #[trigger] pick(i)==(p(i)>q(i)) by {
        if pick(i) {
            let k=choose|k:nat|k<n && sweep(#[trigger] cuts[k as int],times)==sweep(cuts[i as int],times) && p(k)>q(k);
            reconstruct_cuts(cuts[i as int],cuts[k as int],times);
        } else if p(i)>q(i) {assert(sweep(cuts[i as int],times)==sweep(cuts[i as int],times));}
    }
    crate::read_risk::test_extreme(n,p,q,observe);
    finite_event_agreement(n,p,pick,|i:nat|p(i)>q(i));
    finite_event_agreement(n,q,pick,|i:nat|p(i)>q(i));
}
pub proof fn finite_event_agreement(n:nat,w:spec_fn(nat)->real,a:spec_fn(nat)->bool,b:spec_fn(nat)->bool)
    requires forall|i:nat|i<n ==> #[trigger] a(i)==b(i),
    ensures crate::read_risk::event_mass(n,w,a)==crate::read_risk::event_mass(n,w,b),
    decreases n,
{if n>0 {finite_event_agreement((n-1) as nat,w,a,b);}}
}

verus! {
// Replace an event by the earliest observed tick at or after it. None
// represents no such observation, including an event beyond the grid.
pub open spec fn earliest(a:Option<int>,b:Option<int>)->Option<int> {
    match (a,b) {
        (Some(x),Some(y))=>Some(if x<y {x} else {y}),
        (Some(_),_)=>a,(_,_)=>b,
    }
}
pub open spec fn observed_tick(t:Option<int>,grid:Seq<int>)->Option<int> decreases grid.len() {
    if grid.len()==0 {None} else {
        let v=grid.last();
        earliest(observed_tick(t,grid.drop_last()),if released_by(t,v) {Some(v)} else {None})
    }
}
pub proof fn observed_tick_exact(t:Option<int>,grid:Seq<int>)
    ensures ({
        let rounded=observed_tick(t,grid);
        &&& on_grid(rounded,grid)
        &&& rounded matches Some(v) ==> released_by(t,v)
        &&& forall|i:int|0<=i<grid.len() ==> released_by(t,#[trigger] grid[i])==released_by(rounded,grid[i])
    }),
    decreases grid.len(),
{
    if grid.len()>0 {
        let p=grid.drop_last();let v=grid.last();let before=observed_tick(t,p);
        observed_tick_exact(t,p);
        let rounded=observed_tick(t,grid);
        if let Some(x)=rounded {
            if x==v {assert(grid.contains(v));} else {
                assert(p.contains(x));
                let j=choose|j:int|0<=j<p.len() && p[j]==x;
                assert(grid[j]==x);
            }
        }
        assert forall|i:int|0<=i<grid.len() implies released_by(t,#[trigger] grid[i])==released_by(rounded,grid[i]) by {
            if i<p.len() {assert(p[i]==grid[i]);} else {assert(grid[i]==v);}
        }
    }
}
pub open spec fn observed_cuts(c:StageCuts,grid:Seq<int>)->StageCuts {
    (observed_tick(c.0,grid),observed_tick(c.1,grid))
}
pub proof fn finite_grid_equivalence(a:StageCuts,b:StageCuts,grid:Seq<int>)
    ensures (sweep(a,grid)==sweep(b,grid))==(observed_cuts(a,grid)==observed_cuts(b,grid)),
{
    observed_tick_exact(a.0,grid);observed_tick_exact(a.1,grid);
    observed_tick_exact(b.0,grid);observed_tick_exact(b.1,grid);
    let l=observed_cuts(a,grid);let r=observed_cuts(b,grid);
    assert(sweep(l,grid) =~= sweep(a,grid));assert(sweep(r,grid) =~= sweep(b,grid));
    reconstruct_cuts(l,r,grid);
}
}

verus! {
// Realize the sweep inside the stopped-reader model. This driver models
// a successful non-consuming poll at every supplied actual sample time.
pub open spec fn sweep_kernel(grid:Seq<int>)->StageKernel<int> {
    |h:fifo::History<int>|{
        let t=grid[h.len() as int]; (t,fifo::Return::Ordinary(0),t)
    }
}
pub proof fn sweep_transcript(c:StageCuts,grid:Seq<int>,body:Seq<u8>,h:fifo::History<int>,fuel:nat)
    requires body.len()>0,h.len()+fuel<=grid.len(),
    ensures ({
        let reader=|_:fifo::History<int>|Some(fifo::Probe::Poll);
        let rows=fifo::transcript(h,0,body,fuel,reader,stage_driver(c,sweep_kernel(grid)));
        &&& rows.len()==fuel
        &&& forall|j:int|0<=j<fuel ==> {
            let i=h.len() as int+j;let f=sweep(c,grid)[i];
            #[trigger] rows[j]==(grid[i],Some(fifo::Reply::Poll(f.0,f.1)))
        }
    }),
    decreases fuel,
{
    if fuel>0 {
        let reader=|_:fifo::History<int>|Some(fifo::Probe::Poll);
        let d=stage_driver(c,sweep_kernel(grid));let i=h.len() as int;
        let row=fifo::row(d(h),0,body,fifo::Probe::Poll);
        assert(row==(grid[i],Some(fifo::Reply::Poll(released_by(c.0,grid[i]),released_by(c.1,grid[i])))));
        sweep_transcript(c,grid,body,h.push(row),(fuel-1) as nat);
        let rows=fifo::transcript(h,0,body,fuel,reader,d);
        let tail=fifo::transcript(h.push(row),0,body,(fuel-1) as nat,reader,d);
        assert(rows =~= seq![row]+tail);
        assert forall|j:int|0<=j<fuel implies {
            let f=sweep(c,grid)[i+j];
            #[trigger] rows[j]==(grid[i+j],Some(fifo::Reply::Poll(f.0,f.1)))
        } by {if j>0 {assert(rows[j]==tail[j-1]);}}
    }
}
}
