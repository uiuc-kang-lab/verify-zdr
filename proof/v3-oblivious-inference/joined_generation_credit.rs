//! Debit the native generator at the joined receipt on one interleaved execution.
#[path="generate_instruction_count.rs"] mod g;
#[path="joined_service_cut.rs"] pub mod cut;
#[path="joined_unsigned_credit.rs"] pub mod unsigned;
use vstd::prelude::*;
verus! {
pub struct Point {pub pc:g::Cursor,pub inside:nat}
pub open spec fn ordinal(p:Point)->nat {g::progress(p.pc)+g::step_progress(p.pc,p.inside)}
pub open spec fn begin()->Point {Point{pc:g::Cursor::Entry(0),inside:0}}
pub open spec fn end()->Point {Point{pc:g::Cursor::Exit(g::EXIT as nat),inside:0}}
pub open spec fn native(a:Point,e:cut::Event,b:Point)->bool {
    match e {
        cut::Event::GenerateRun(n)=>{
            let w=g::Window{begin:a.pc,end:b.pc};
            let off=g::StepOffsets{begin:a.inside,end:b.inside};
            g::step_window(w,off) && n==g::count(w)+g::steps(w,off)
        },
        cut::Event::BeginGenerate=>a==begin() && b==a,
        cut::Event::EndGenerate=>a==end() && b==a,
        _=>b==a,
    }
}
pub open spec fn after(p:cut::Phase)->bool {
    matches!(p,cut::Phase::Returned|cut::Phase::Terminated|cut::Phase::Joined|
               cut::Phase::Sealed|cut::Phase::Delivered|cut::Phase::Signed)
}
pub open spec fn observed(s:Seq<cut::State>,e:Seq<cut::Event>,p:Seq<Point>)->bool {
    &&& s.len()==e.len()+1 && p.len()==s.len()
    &&& forall|i:int| 0<=i<e.len() ==> #[trigger] cut::step(s[i],e[i],s[i+1])
    &&& forall|i:int| 0<=i<e.len() ==> #[trigger] native(p[i],e[i],p[i+1])
}
// Once the worker returns (or skips), every later event preserves its cursor.
proof fn advance(s:cut::State,e:cut::Event,t:cut::State,a:Point,b:Point)
    requires cut::step(s,e,t),native(a,e,b),
    ensures t.model+ordinal(a)==s.model+ordinal(b),
        after(s.phase) ==> after(t.phase) && a==b,
        e==cut::Event::EndGenerate ==> after(t.phase) && b==end(),
{
    match e {
        cut::Event::Other(_) | cut::Event::GenerateRun(_) | cut::Event::Open | cut::Event::Sign=>{},
        _=>{match s.phase {_=>{}}}
    }
}
pub proof fn follow(s:Seq<cut::State>,e:Seq<cut::Event>,p:Seq<Point>,j:nat)
    requires observed(s,e,p),j<=e.len(),s[0].model==0,p[0]==begin(),
    ensures s[j as int].model==ordinal(p[j as int]),
        forall|k:int| 0<=k<j && #[trigger] e[k]==cut::Event::EndGenerate ==>
            after(s[j as int].phase) && p[j as int]==end(),
    decreases j,
{
    assert(ordinal(begin())==0) by(compute_only);
    if j>0 {
        let i=j as int-1;
        follow(s,e,p,i as nat);
        advance(s[i],e[i],s[i+1],p[i],p[i+1]);
        assert forall|k:int| 0<=k<j && #[trigger] e[k]==cut::Event::EndGenerate implies
            after(s[j as int].phase) && p[j as int]==end() by {if k<i {assert(after(s[i].phase));}}
    }
}
proof fn decoder_bound(r:nat,n:nat)
    requires r<=n,
    ensures g::prefix(r)<=g::prefix(n),
    decreases n-r,
{
    if r<n {decoder_bound(r,(n-1) as nat);g::next_step((n-1) as nat);}
}
proof fn capacity(a:Point)
    requires g::valid(a.pc),g::admissible(a.pc,a.inside),
    ensures ordinal(a)<=2_015_148_178_841,
{
    let w=g::Window{begin:a.pc,end:a.pc};
    g::completed(w,a.pc);
    assert(g::prefix(262)==2_013_595_683_496) by(compute_only);
    match a.pc {
        g::Cursor::Round(r,phase,n)=>{
            g::next_step(r);decoder_bound(r+1,g::ROUNDS as nat);
            match phase {_=>{}}
        },
        g::Cursor::Entry(_)|g::Cursor::Exit(_)=>{},
    }
}
pub proof fn bounded(s:Seq<cut::State>,e:Seq<cut::Event>,p:Seq<Point>,j:nat)
    requires observed(s,e,p),j<=e.len(),s[0].model==0,p[0]==begin(),
    ensures g::valid(p[j as int].pc),g::admissible(p[j as int].pc,p[j as int].inside),
        s[j as int].model==ordinal(p[j as int])<=2_015_148_178_841,
    decreases j,
{
    if j>0 {
        let i=j as int-1;
        bounded(s,e,p,i as nat);
        assert(native(p[i],e[i],p[i+1]));
        match e[i] {cut::Event::GenerateRun(_)=>{},_=>{}}
    }
    follow(s,e,p,j);capacity(p[j as int]);
}
pub proof fn signed(s:Seq<cut::State>,e:Seq<cut::Event>,p:Seq<Point>,completed:int)
    requires observed(s,e,p),s[0].phase==cut::Phase::Before,s[0].model==0,p[0]==begin(),
        0<=completed<e.len(),e[completed]==cut::Event::EndGenerate,s.last().phase==cut::Phase::Signed,
    ensures s.last().model==2_015_148_178_841,
            s.last().open+2_015_148_178_841<=s.last().sign,
{
    follow(s,e,p,e.len());
    assert(p[e.len() as int]==end());
    assert(ordinal(end())==2_015_148_178_841) by(compute_only);
    cut::physical_credit(s,e);
}
// The enrolled sync_channel has one slot, one attempt, and one owned
// receiver. Dropping the sender does not discard an already queued value.
pub enum Slot {Empty,Queued,Taken,Disconnected}
pub struct Queue {pub slot:Slot,pub closed:bool}
pub open spec fn queue(q:Queue,e:cut::Event,n:Queue,mx:u32,cw:u16)->bool {
    match e {
        cut::Event::AuthenticatedJob=> !q.closed && n==Queue{slot:
            if q.slot==Slot::Empty {Slot::Queued} else {q.slot},closed:q.closed},
        cut::Event::Other(_)=> n==q || n==Queue{closed:true,..q} ||
            (q.slot==Slot::Queued && n==Queue{slot:Slot::Taken,..q}) ||
            (q.closed && q.slot==Slot::Empty && n==Queue{slot:Slot::Disconnected,..q}),
        cut::Event::Skip=> n==q && (q.slot==Slot::Disconnected ||
            (q.slot==Slot::Taken && ((mx & 0xffffffc0u32)!=0x1f80u32 || cw!=0x037fu16))),
        cut::Event::BeginGenerate=>n==q && q.slot==Slot::Taken,
        _=>n==q,
    }
}
pub open spec fn compatible(phase:cut::Phase,q:Queue)->bool {
    if matches!(phase,cut::Phase::Before|cut::Phase::Open) {
        q.slot==Slot::Empty || (q.closed && q.slot==Slot::Disconnected)
    } else {q.slot==Slot::Queued || q.slot==Slot::Taken}
}
// Ordinary uninterrupted setup loads the two enrolled control words. The
// six floating-point status bits of MXCSR need not agree between executions.
proof fn queue_step(s:cut::State,e:cut::Event,t:cut::State,q:Queue,n:Queue,flags:u32)
    requires cut::step(s,e,t),compatible(s.phase,q),
        queue(q,e,n,0x1f80u32|(flags&63u32),0x037fu16),
    ensures compatible(t.phase,n),e!=cut::Event::Skip,
        after(t.phase) ==> after(s.phase) || e==cut::Event::EndGenerate,
{
    assert(((0x1f80u32|(flags&63u32)) & 0xffffffc0u32)==0x1f80u32) by(bit_vector);
    match e {
        cut::Event::Other(_) | cut::Event::GenerateRun(_) | cut::Event::Open | cut::Event::Sign=>{},
        _=>{match s.phase {_=>{}}}
    }
}
pub open spec fn queues(e:Seq<cut::Event>,q:Seq<Queue>,flags:Seq<u32>)->bool {
    q.len()==e.len()+1 && flags.len()==e.len() && q[0]==Queue{slot:Slot::Empty,closed:false} &&
    forall|i:int| 0<=i<e.len() ==> #[trigger] queue(q[i],e[i],q[i+1],0x1f80u32|(flags[i]&63u32),0x037fu16)
}
proof fn ordinary(s:Seq<cut::State>,e:Seq<cut::Event>,p:Seq<Point>,q:Seq<Queue>,f:Seq<u32>,j:nat)
    requires observed(s,e,p),queues(e,q,f),s[0].phase==cut::Phase::Before,j<=e.len(),
    ensures compatible(s[j as int].phase,q[j as int]),
        after(s[j as int].phase) ==> exists|k:int| 0<=k<j && #[trigger] e[k]==cut::Event::EndGenerate,
    decreases j,
{
    if j>0 {
        let i=j as int-1;
        ordinary(s,e,p,q,f,i as nat);
        queue_step(s[i],e[i],s[i+1],q[i],q[i+1],f[i]);
        if e[i]==cut::Event::EndGenerate {
            assert(exists|k:int| 0<=k<j && #[trigger] e[k]==cut::Event::EndGenerate);
        }
    }
}
pub proof fn ordinary_signed(s:Seq<cut::State>,e:Seq<cut::Event>,p:Seq<Point>,q:Seq<Queue>,f:Seq<u32>)
    requires observed(s,e,p),queues(e,q,f),s[0].phase==cut::Phase::Before,
        s[0].model==0,p[0]==begin(),s.last().phase==cut::Phase::Signed,
    ensures s.last().model==2_015_148_178_841,s.last().open+2_015_148_178_841<=s.last().sign,
{
    ordinary(s,e,p,q,f,e.len());
    assert(after(s[e.len() as int].phase));
    let k=choose|k:int| 0<=k<e.len() && #[trigger] e[k]==cut::Event::EndGenerate;
    signed(s,e,p,k);
}

// Frontiers are events on the matching session. Project the request-release
// marker before the authenticated job, and the response marker after signing.
proof fn no_job(s:Seq<cut::State>,e:Seq<cut::Event>,p:Seq<Point>,j:nat)
    requires observed(s,e,p),s[0].phase==cut::Phase::Before,s[0].model==0,j<=e.len(),
        forall|i:int| 0<=i<j ==> #[trigger] e[i]!=cut::Event::AuthenticatedJob,
    ensures (s[j as int].phase==cut::Phase::Before || s[j as int].phase==cut::Phase::Open) && s[j as int].model==0,
    decreases j,
{
    if j>0 {
        let i=j as int-1;no_job(s,e,p,i as nat);
        assert(e[i]!=cut::Event::AuthenticatedJob);
        assert(cut::step(s[i],e[i],s[i+1]));
        match e[i] {
            cut::Event::Other(_) | cut::Event::GenerateRun(_) | cut::Event::Open | cut::Event::Sign=>{},
            _=>{match s[i].phase {_=>{}}}
        }
    }
}
pub proof fn frontiers(s:Seq<cut::State>,e:Seq<cut::Event>,p:Seq<Point>,q:Seq<Queue>,f:Seq<u32>,
    early:nat,issued:nat,late:nat)
    requires observed(s,e,p),queues(e,q,f),s[0].phase==cut::Phase::Before,s[0].model==0,
        p[0]==begin(),early<=issued<=late<=e.len(),s[issued as int].phase==cut::Phase::Signed,
        forall|i:int| 0<=i<early ==> #[trigger] e[i]!=cut::Event::AuthenticatedJob,
    ensures s[early as int].model==0,s[late as int].model==2_015_148_178_841,
{
    no_job(s,e,p,early);
    ordinary(s,e,p,q,f,issued);
    assert(after(s[issued as int].phase));
    let k=choose|k:int| 0<=k<issued && #[trigger] e[k]==cut::Event::EndGenerate;
    follow(s,e,p,late);
    assert(p[late as int]==end());
    assert(ordinal(end())==2_015_148_178_841) by(compute_only);
}

}
