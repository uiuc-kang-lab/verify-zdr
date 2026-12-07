//! Non-consuming recipient probes during a single successful atomic publication.
use vstd::prelude::*;

verus! {
pub struct Bounds { pub ws:nat, pub we:nat, pub cs:nat, pub ce:nat }
pub open spec fn ordered(b:Bounds)->bool {b.ws<=b.we<b.cs<=b.ce}
pub open spec fn phase(write:nat,close:nat,probe:nat)->nat {
    if probe<write {0} else if probe<close {1} else {2}
}
pub open spec fn low(b:Bounds,t:nat)->nat { phase(b.we,b.ce,t) }
pub open spec fn high(b:Bounds,t:nat)->nat { phase(b.ws,b.cs,t) }
pub open spec fn possible(b:Bounds,t:nat,k:nat)->bool {
    exists|w:nat,c:nat| b.ws<=w<=b.we && b.cs<=c<=b.ce && #[trigger] phase(w,c,t)==k
}

pub proof fn support(b:Bounds,t:nat,k:nat)
    requires ordered(b),
    ensures possible(b,t,k)==(low(b,t)<=k<=high(b,t)),low(b,t)<=high(b,t),
{
    if low(b,t)<=k<=high(b,t) {
        if k==low(b,t) {assert(phase(b.we,b.ce,t)==k);}
        else if k==high(b,t) {assert(phase(b.ws,b.cs,t)==k);}
        else {assert(phase(b.ws,b.ce,t)==k);}
    }
}

// Each phase is observable from FIONREAD and POLLHUP on an undrained
// pipe holding a nonempty record. All comparisons here share its length.
pub open spec fn view(k:nat,n:nat)->(nat,bool) {(if k==0 {0} else {n},k==2)}
pub proof fn probe(a:Bounds,b:Bounds,t:nat,n:nat)
    requires ordered(a),ordered(b),n>0,
    ensures ({
        let disjoint=high(a,t)<low(b,t) || high(b,t)<low(a,t);
        let singleton=low(a,t)==high(a,t) && low(b,t)==high(b,t) && low(a,t)==low(b,t);
        &&& disjoint==!(exists|i:nat,j:nat| #[trigger] possible(a,t,i) && #[trigger] possible(b,t,j) && view(i,n)==view(j,n))
        &&& singleton==!(exists|i:nat,j:nat| #[trigger] possible(a,t,i) && #[trigger] possible(b,t,j) && view(i,n)!=view(j,n))
    }),
{
    let x=low(a,t);let y=low(b,t);let u=high(a,t);let v=high(b,t);
    support(a,t,x);support(b,t,y);support(a,t,u);support(b,t,v);
    let k=if x>y {x} else {y};
    support(a,t,k);support(b,t,k);
    assert forall|i:nat,j:nat| #[trigger] possible(a,t,i) && #[trigger] possible(b,t,j)
        implies x<=i<=u && y<=j<=v && (view(i,n)==view(j,n))==(i==j) by {
        support(a,t,i);support(b,t,j);
    }
}
}

verus! {
// Invert a finite history of non-consuming phase observations. Start with
// any public bounds on the two event times, including an empty rectangle.
pub open spec fn admits(b:Bounds,w:nat,c:nat)->bool {
    b.ws<=w<=b.we && b.cs<=c<=b.ce
}
pub open spec fn narrow(b:Bounds,t:nat,k:nat)->Bounds {
    Bounds{
        ws:if k==0 && b.ws<=t {t+1} else {b.ws},
        we:if k>0 && b.we>t {t} else {b.we},
        cs:if k<2 && b.cs<=t {t+1} else {b.cs},
        ce:if k==2 && b.ce>t {t} else {b.ce},
    }
}
pub open spec fn fit(b:Bounds,obs:Seq<(nat,nat)>)->Bounds decreases obs.len() {
    if obs.len()==0 {b} else {fit(narrow(b,obs[0].0,obs[0].1),obs.drop_first())}
}
pub open spec fn matches(w:nat,c:nat,obs:Seq<(nat,nat)>)->bool decreases obs.len() {
    obs.len()==0 || (phase(w,c,obs[0].0)==obs[0].1 && matches(w,c,obs.drop_first()))
}
pub proof fn exact_history(b:Bounds,obs:Seq<(nat,nat)>,w:nat,c:nat)
    requires w<=c, forall|i:int| 0<=i<obs.len() ==> (#[trigger] obs[i]).1<=2,
    ensures admits(fit(b,obs),w,c)==(admits(b,w,c) && matches(w,c,obs)),
    decreases obs.len(),
{
    if obs.len()>0 {
        let (t,k)=obs[0];
        let next=narrow(b,t,k);
        assert(admits(next,w,c)==(admits(b,w,c) && phase(w,c,t)==k));
        assert forall|i:int| 0<=i<obs.drop_first().len() implies (#[trigger] obs.drop_first()[i]).1<=2 by {
            assert(obs.drop_first()[i]==obs[i+1]);
        }
        exact_history(next,obs.drop_first(),w,c);
    }
}
}

verus! {
// One owner, one nonempty atomic write and a single last-writer close.
// Commands name separate syscalls. A successful read consumes exactly
// the returned prefix; FIONREAD and poll leave the cursor unchanged.
pub enum Cmd { Read(nat), Count, Ready }
pub enum Reply { Data(Seq<u8>), Again, Count(nat), Ready(bool,bool) }
pub struct Call {pub start:nat,pub end:nat,pub cmd:Cmd,pub got:Reply}
pub open spec fn result(data:Seq<u8>,used:nat,k:nat,q:Cmd)->Reply {
    let remaining=if k==0 {0nat} else {(data.len()-used) as nat};
    match q {
        Cmd::Count=>Reply::Count(remaining),
        Cmd::Ready=>Reply::Ready(remaining>0,k==2),
        Cmd::Read(n)=>if n>0 && remaining==0 && k<2 {Reply::Again} else {
            let count=if remaining<n {remaining} else {n};
            Reply::Data(data.subrange(used as int,(used+count) as int))
        },
    }
}

pub open spec fn consumed(r:Reply)->nat {match r {Reply::Data(s)=>s.len(),_=>0}}
pub open spec fn allowed(d:Seq<u8>,u:nat,row:Call,k:nat)->bool {result(d,u,k,row.cmd)==row.got}
pub open spec fn band(d:Seq<u8>,u:nat,row:Call)->(nat,nat) {
    let a=allowed(d,u,row,0);let b=allowed(d,u,row,1);let c=allowed(d,u,row,2);
    (if a {0} else if b {1} else if c {2} else {3},
     if c {2} else if b {1} else {0})
}
pub proof fn phases(d:Seq<u8>,u:nat,row:Call,k:nat)
    requires u<=d.len(),k<=2,
    ensures allowed(d,u,row,k)==(band(d,u,row).0<=k<=band(d,u,row).1),
            allowed(d,u,row,k) ==> u+consumed(row.got)<=d.len(),
{
    match row.cmd {Cmd::Read(n)=>{},Cmd::Count=>{},Cmd::Ready=>{}}
}

pub open spec fn restrict(b:Bounds,row:Call,l:nat,h:nat)->Bounds {
    if l>h || row.start>row.end {Bounds{ws:1,we:0,cs:b.cs,ce:b.ce}} else {Bounds{
        ws:if h==0 && b.ws<=row.start {row.start+1} else {b.ws},
        we:if l>=1 && b.we>row.end {row.end} else {b.we},
        cs:if h<2 && b.cs<=row.start {row.start+1} else {b.cs},
        ce:if l==2 && b.ce>row.end {row.end} else {b.ce},
    }}
}
pub open spec fn explains(w:nat,c:nat,d:Seq<u8>,u:nat,row:Call)->bool {
    exists|t:nat| row.start<=t<=row.end && allowed(d,u,row,#[trigger] phase(w,c,t))
}
pub proof fn syscall(b:Bounds,w:nat,c:nat,d:Seq<u8>,u:nat,row:Call)
    requires w<c,u<=d.len(),
    ensures ({
        let (l,h)=band(d,u,row);
        &&& admits(restrict(b,row,l,h),w,c)==(admits(b,w,c) && explains(w,c,d,u,row))
        &&& explains(w,c,d,u,row) ==> u+consumed(row.got)<=d.len()
    }),
{
    let (l,h)=band(d,u,row);
    if admits(restrict(b,row,l,h),w,c) {
        let threshold=if l==2 {c} else if l==1 {w} else {0nat};
        let t=if row.start<threshold {threshold} else {row.start};
        phases(d,u,row,phase(w,c,t));
        assert(row.start<=t<=row.end && allowed(d,u,row,phase(w,c,t)));
    }
    if explains(w,c,d,u,row) {
        let t=choose|t:nat| row.start<=t<=row.end && allowed(d,u,row,#[trigger] phase(w,c,t));
        phases(d,u,row,phase(w,c,t));
    }
}
pub open spec fn read_fit(b:Bounds,d:Seq<u8>,u:nat,rows:Seq<Call>)->Bounds decreases rows.len() {
    if rows.len()==0 {b} else {
        let row=rows[0];let (l,h)=band(d,u,row);
        read_fit(restrict(b,row,l,h),d,u+consumed(row.got),rows.drop_first())
    }
}
pub open spec fn history(w:nat,c:nat,d:Seq<u8>,u:nat,rows:Seq<Call>)->bool decreases rows.len() {
    rows.len()==0 || (explains(w,c,d,u,rows[0]) &&
        history(w,c,d,u+consumed(rows[0].got),rows.drop_first()))
}
proof fn subset(b:Bounds,d:Seq<u8>,u:nat,rows:Seq<Call>,w:nat,c:nat)
    ensures admits(read_fit(b,d,u,rows),w,c) ==> admits(b,w,c),
    decreases rows.len(),
{
    if rows.len()>0 {
        let row=rows[0];let (l,h)=band(d,u,row);
        subset(restrict(b,row,l,h),d,u+consumed(row.got),rows.drop_first(),w,c);
    }
}
// For ordered, non-overlapping calls the witnesses lie in call order.
// A policy may have chosen each demand from the preceding replies.
pub proof fn exact_reads(b:Bounds,d:Seq<u8>,u:nat,rows:Seq<Call>,w:nat,c:nat)
    requires w<c,u<=d.len(),
    ensures admits(read_fit(b,d,u,rows),w,c)==(admits(b,w,c) && history(w,c,d,u,rows)),
    decreases rows.len(),
{
    if rows.len()>0 {
        let row=rows[0];let (l,h)=band(d,u,row);let next=restrict(b,row,l,h);
        syscall(b,w,c,d,u,row);
        if explains(w,c,d,u,row) {
            exact_reads(next,d,u+consumed(row.got),rows.drop_first(),w,c);
        } else {
            subset(next,d,u+consumed(row.got),rows.drop_first(),w,c);
        }
    }
}
}
