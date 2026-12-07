//! Exact blind-ticket coverage for one addressed private delivery.
use crate::{addressed::{self,Address},addressed_delivery as d,experiment as e,receipt_delivery::Stage};
use vstd::prelude::*;

verus! {

pub open spec fn record(q:e::State<()>,a:Address) -> Option<Seq<u8>> {
    let k=addressed::key(a);
    if q.0.awaiting_receipt.contains_key(k) {Some(q.0.awaiting_receipt[k].record)} else {None}
}

// Half-open ticket interval. B itself is the ticket that always withholds
// through B polls. The bounds may coincide (no admissible ticket).
pub struct Window {pub low:nat,pub high:nat}
pub open spec fn contains(w:Window,t:nat)->bool { w.low<=t<w.high }

pub open spec fn window(owner:Address,l:e::State<()>,r:e::State<()>,h:d::History,
    i:nat,b:nat,cmd:d::Command,truth:d::Truth,done:d::Writer) -> Window
    decreases b,
{
    if b==0 || cmd(h).is_none() {Window{low:0,high:i+b+1}} else {
        let addressed=cmd(h)==Some(owner);
        let actual=addressed && truth(h)==Stage::Available && record(l,owner).is_some();
        let eligible=addressed && done(h) && record(r,owner).is_some();
        if actual {
            Window{low:0,high:if eligible && record(l,owner)==record(r,owner) {i+1} else {0}}
        } else {
            let tail=window(owner,l,r,h.push(seq![]),i+1,(b-1) as nat,cmd,truth,done);
            Window{low:if eligible && tail.low<i+1 {i+1} else {tail.low},high:tail.high}
        }
    }
}

// Once both arms have returned their sole entry, every further reply is
// empty. Commands and stops may still depend on the bytes already returned.
proof fn drained(owner:Address,l:e::State<()>,r:e::State<()>,h:d::History,i:nat,b:nat,
    ticket:nat,cmd:d::Command,t:d::Truth,w:d::Writer)
    requires record(l,owner).is_none(),record(r,owner).is_none(),
    ensures d::run(owner,None,(l,i),h,b,cmd,t,w).1==
            d::run(owner,Some((0,ticket)),(r,i),h,b,cmd,t,w).1,
    decreases b,
{
    if b>0 && cmd(h).is_some() {drained(owner,l,r,h.push(seq![]),i+1,(b-1) as nat,ticket,cmd,t,w);}
}

proof fn extends(owner:Address,p:Option<d::Pair>,s:d::State,h:d::History,b:nat,
    cmd:d::Command,t:d::Truth,w:d::Writer)
    ensures h.is_prefix_of(d::run(owner,p,s,h,b,cmd,t,w).1),
    decreases b,
{
    if b>0 && cmd(h).is_some() {
        let a=cmd(h).unwrap();
        let out=match p {
            Some(k)=>{let x=d::scheduled(owner,k)(s,w(h),a,((),()));(x.0.0,x.2)},
            None=>{let x=addressed::poll(s.0,a,a==owner && t(h)==Stage::Available);(x.0,x.2)},
        };
        extends(owner,p,(out.0,s.1+1),h.push(out.1),(b-1) as nat,cmd,t,w);
    }
}

pub proof fn exact(owner:Address,l:e::State<()>,r:e::State<()>,h:d::History,i:nat,b:nat,
    ticket:nat,cmd:d::Command,t:d::Truth,w:d::Writer)
    requires ticket<=i+b,
    ensures contains(window(owner,l,r,h,i,b,cmd,t,w),ticket)==
        (d::run(owner,None,(l,i),h,b,cmd,t,w).1==
         d::run(owner,Some((0,ticket)),(r,i),h,b,cmd,t,w).1),
    decreases b,
{
    if b>0 && cmd(h).is_some() {
        let a=cmd(h).unwrap();
        let left=addressed::poll(l,a,a==owner && t(h)==Stage::Available);
        let p=(0nat,ticket);
        let right=d::scheduled(owner,p)((r,i),w(h),a,((),()));
        d::authorization(owner,p,(r,i),a,w(h));
        let actual=a==owner && t(h)==Stage::Available && record(l,owner).is_some();
        let eligible=a==owner && w(h) && record(r,owner).is_some();
        assert((left.2.len()>0)==actual && (right.2.len()>0)==(eligible && i>=ticket));
        if actual && eligible && i>=ticket {
            assert(left.2[0]==addressed::reply(owner,record(l,owner).unwrap()));
            assert(right.2[0]==addressed::reply(owner,record(r,owner).unwrap()));
            assert((left.2==right.2)==(record(l,owner)==record(r,owner)));
        }
        if left.2!=right.2 {
            extends(owner,None,(left.0,i+1),h.push(left.2),(b-1) as nat,cmd,t,w);
            extends(owner,Some(p),right.0,h.push(right.2),(b-1) as nat,cmd,t,w);
            let x=d::run(owner,None,(l,i),h,b,cmd,t,w).1;
            let y=d::run(owner,Some(p),(r,i),h,b,cmd,t,w).1;
            assert(h.push(left.2).is_prefix_of(x));
            assert(h.push(right.2).is_prefix_of(y));
            assert(h.push(left.2)[h.len() as int]==left.2);
            assert(h.push(right.2)[h.len() as int]==right.2);
            assert(x[h.len() as int]==left.2 && y[h.len() as int]==right.2);
        } else if left.2.len()>0 {
            drained(owner,left.0,right.0.0,h.push(left.2),i+1,(b-1) as nat,ticket,cmd,t,w);
        } else {
            exact(owner,l,r,h.push(seq![]),i+1,(b-1) as nat,ticket,cmd,t,w);
        }
    }
}

pub open spec fn matches(owner:Address,l:e::State<()>,r:e::State<()>,b:nat,
    n:nat,cmd:d::Command,t:d::Truth,w:d::Writer)->nat decreases n {
    if n==0 {0} else {
        let k=(n-1) as nat;
        matches(owner,l,r,b,k,cmd,t,w)+
            if d::run(owner,None,(l,0),seq![],b,cmd,t,w).1==
               d::run(owner,Some((0,k)),(r,0),seq![],b,cmd,t,w).1 {1nat} else {0nat}
    }
}

pub proof fn count(owner:Address,l:e::State<()>,r:e::State<()>,b:nat,n:nat,
    cmd:d::Command,t:d::Truth,w:d::Writer)
    requires n<=b+1,
    ensures ({
        let v=window(owner,l,r,seq![],0,b,cmd,t,w);
        let upper=if n<v.high {n} else {v.high};
        matches(owner,l,r,b,n,cmd,t,w)==if upper>v.low {(upper-v.low) as nat} else {0nat}
    }),
    decreases n,
{
    if n>0 {
        count(owner,l,r,b,(n-1) as nat,cmd,t,w);
        exact(owner,l,r,seq![],0,b,(n-1) as nat,cmd,t,w);
    }
}
}

verus! {
// Four polls. An intervening command addresses another socket. The writer
// is ready throughout, and the source first delivers at index 2.
pub proof fn four_polls(owner:Address,other:Address,l:e::State<()>,r:e::State<()>)
    requires owner!=other,record(l,owner).is_some(),record(l,owner)==record(r,owner),
    ensures ({
        let cmd=|h:d::History|Some(if h.len()==1 {other} else {owner});
        let t=|h:d::History|if h.len()>=2 {Stage::Available} else {Stage::Writing};
        let w=|_:d::History|true;
        matches(owner,l,r,4,5,cmd,t,w)==2
    }),
{
    let cmd=|h:d::History|Some(if h.len()==1 {other} else {owner});
    let t=|h:d::History|if h.len()>=2 {Stage::Available} else {Stage::Writing};
    let w=|_:d::History|true;
    reveal_with_fuel(window,4);
    count(owner,l,r,4,5,cmd,t,w);
}
}

verus! {
// Other-channel discrepancies may depend on the SAME ticket. Charge
// failures inside the matching interval exactly once. Tests may use both
// the public transcript and the entire addressed private history.
#[verifier::reject_recursive_types(P)]
pub struct Trial<P> {
    pub owner:Address,pub left:e::State<()>,pub right:e::State<()>,
    pub command:d::Command,pub truth:d::Truth,pub writer:d::Writer,
    pub public_l:spec_fn(nat)->P,pub public_r:spec_fn(nat)->P,
    pub test:spec_fn(P,d::History)->bool,
}
pub open spec fn loss<P>(r:Trial<P>,b:nat,k:nat)->bool {
    !contains(window(r.owner,r.left,r.right,seq![],0,b,r.command,r.truth,r.writer),k)
        || (r.public_l)(k)!=(r.public_r)(k)
}
pub open spec fn accepted<P>(r:Trial<P>,b:nat,k:nat,left:bool)->bool {
    let q=if left {r.left} else {r.right};
    let p=if left {None} else {Some((0nat,k))};
    (r.test)(if left {(r.public_l)(k)} else {(r.public_r)(k)},
        d::run(r.owner,p,(q,0),seq![],b,r.command,r.truth,r.writer).1)
}
pub open spec fn tally(f:spec_fn(nat)->bool,n:nat)->nat decreases n {
    if n==0 {0} else {let k=(n-1) as nat; tally(f,k)+if f(k) {1nat} else {0nat}}
}
pub proof fn test_bound<P>(r:Trial<P>,b:nat,n:nat)
    requires n<=b+1,
    ensures ({
        let x=tally(|k:nat|accepted(r,b,k,true),n);
        let y=tally(|k:nat|accepted(r,b,k,false),n);
        let lost=tally(|k:nat|loss(r,b,k),n);
        &&& x<=y+lost && y<=x+lost
    }),
    decreases n,
{
    if n>0 {
        let k=(n-1) as nat;
        exact(r.owner,r.left,r.right,seq![],0,b,k,r.command,r.truth,r.writer);
        assert(!loss(r,b,k) ==> accepted(r,b,k,true)==accepted(r,b,k,false));
        test_bound(r,b,k);
    }
}
}
