//! Ticket coverage for an ordered private reader across adaptive cuts.
use vstd::prelude::*;

verus! {

// Paths from (0,0) consisting of poll and byte steps. Put all unused
// byte steps after the last poll. Pascal's recurrence counts C(p+b,p).
pub open spec fn tickets(p: nat, b: nat) -> nat
    decreases p+b,
{
    if p == 0 || b == 0 { 1 } else {
        tickets((p-1) as nat,b) + tickets(p,(b-1) as nat)
    }
}

pub proof fn positive(p: nat,b: nat)
    ensures tickets(p,b) >= 1,
    decreases p+b,
{
    if p > 0 && b > 0 { positive((p-1) as nat,b); }
}

// Emit the cumulative quota at each poll. The first interval takes a
// poll step now. The second consumes one byte of quota before retrying.
pub open spec fn quotas(p: nat,b: nat,used: nat,t: nat) -> Seq<nat>
    decreases p+b,
{
    if p == 0 { Seq::empty() }
    else if b == 0 || t < tickets((p-1) as nat,b) {
        seq![used] + quotas((p-1) as nat,b,used,t)
    } else {
        quotas(p,(b-1) as nat,used+1,(t-tickets((p-1) as nat,b)) as nat)
    }
}

pub open spec fn legal(xs: Seq<nat>,lo: nat,hi: nat) -> bool
    decreases xs.len(),
{
    xs.len()==0 || (lo <= xs[0] <= hi && legal(xs.drop_first(),xs[0],hi))
}

// Adaptive stop can leave unused polls. Cover only observations actually made.
pub proof fn cover(xs: Seq<nat>,p: nat,b: nat,used: nat) -> (t: nat)
    requires xs.len() <= p, legal(xs,used,used+b),
    ensures t < tickets(p,b), quotas(p,b,used,t).take(xs.len() as int) == xs,
    decreases p+b,
{
    if xs.len()==0 {
        positive(p,b);
        assert(quotas(p,b,used,0).take(0) =~= xs);
        return 0;
    }
    if xs[0]==used {
        let rest = cover(xs.drop_first(),(p-1) as nat,b,used);
        let tail=quotas((p-1) as nat,b,used,rest);
        path_length((p-1) as nat,b,used,rest);
        assert(quotas(p,b,used,rest)==seq![used]+tail);
        assert forall|i:int| 1<=i<xs.len() implies tail[i-1]==#[trigger] xs[i] by {
            assert(tail.take(xs.drop_first().len() as int)[i-1]==xs.drop_first()[i-1]);
        }
        assert(quotas(p,b,used,rest).take(xs.len() as int) =~= xs);
        return rest;
    }
    let later = cover(xs,p,(b-1) as nat,used+1);
    tickets((p-1) as nat,b)+later
}

pub proof fn ordered_quotas(p:nat,b:nat,used:nat,t:nat)
    ensures legal(quotas(p,b,used,t),used,used+b),
    decreases p+b,
{
    if p>0 {
        if b==0 || t<tickets((p-1) as nat,b) {
            let tail=quotas((p-1) as nat,b,used,t);
            ordered_quotas((p-1) as nat,b,used,t);
            assert(quotas(p,b,used,t).drop_first() =~= tail);
        } else {
            let rest=(t-tickets((p-1) as nat,b)) as nat;
            ordered_quotas(p,(b-1) as nat,used+1,rest);
        }
    }
}

// Each poll returns just the next bytes. Some(empty) vs EOF, status,
// actual read count requests and timing may be separate observations.
pub type History = Seq<Seq<u8>>;
pub type Next = spec_fn(History) -> Option<nat>; // requested read capacity, or stop
pub type Actual = spec_fn(History) -> nat; // cumulative bytes returned at this cut

pub open spec fn smaller(a:nat,b:nat) -> nat { if a<b { a } else { b } }

pub open spec fn reference(body: Seq<u8>, h: History, pos:nat, fuel:nat,
                           policy:Next, actual:Actual) -> Seq<nat>
    decreases fuel,
{
    if fuel==0 || policy(h).is_none() { Seq::empty() } else {
        let end=actual(h);
        let bytes=body.subrange(pos as int,end as int);
        seq![end]+reference(body,h.push(bytes),end,(fuel-1) as nat,policy,actual)
    }
}

pub open spec fn valid(body:Seq<u8>,h:History,pos:nat,fuel:nat,policy:Next,actual:Actual) -> bool
    decreases fuel,
{
    if fuel==0 || policy(h).is_none() { true } else {
        let end=actual(h);
        &&& pos<=end<=body.len()
        &&& end-pos<=policy(h).unwrap()
        &&& valid(body,h.push(body.subrange(pos as int,end as int)),end,
                  (fuel-1) as nat,policy,actual)
    }
}

pub proof fn reference_bounds(body:Seq<u8>,h:History,pos:nat,fuel:nat,policy:Next,actual:Actual)
    requires valid(body,h,pos,fuel,policy,actual), body.len()<=256,
    ensures ({
        let xs=reference(body,h,pos,fuel,policy,actual);
        xs.len()<=fuel && legal(xs,pos,256)
    }),
    decreases fuel,
{
    if fuel>0 && policy(h).is_some() {
        let end=actual(h);
        let tail_h=h.push(body.subrange(pos as int,end as int));
        reference_bounds(body,tail_h,end,(fuel-1) as nat,policy,actual);
        let xs=reference(body,h,pos,fuel,policy,actual);
        assert(xs.drop_first() =~= reference(body,tail_h,end,(fuel-1) as nat,policy,actual));
    }
}

// The protected endpoint enforces both the actual record length and the
// requested capacity. Only the public quota originates at the predictor.
pub open spec fn simulate(body:Seq<u8>,h:History,pos:nat,fuel:nat,policy:Next,q:Seq<nat>) -> History
    decreases fuel,
{
    if fuel==0 || policy(h).is_none() || q.len()==0 { h } else {
        let end=smaller(smaller(q[0],body.len()),pos+policy(h).unwrap());
        simulate(body,h.push(body.subrange(pos as int,end as int)),end,(fuel-1) as nat,
                 policy,q.drop_first())
    }
}

pub open spec fn real(body:Seq<u8>,h:History,pos:nat,fuel:nat,policy:Next,actual:Actual) -> History
    decreases fuel,
{
    if fuel==0 || policy(h).is_none() { h } else {
        let end=actual(h);
        real(body,h.push(body.subrange(pos as int,end as int)),end,(fuel-1) as nat,policy,actual)
    }
}

pub proof fn same_history(body:Seq<u8>,h:History,pos:nat,fuel:nat,policy:Next,actual:Actual,q:Seq<nat>)
    requires valid(body,h,pos,fuel,policy,actual),
        q.take(reference(body,h,pos,fuel,policy,actual).len() as int)==reference(body,h,pos,fuel,policy,actual),
        q.len()>=reference(body,h,pos,fuel,policy,actual).len(),
    ensures simulate(body,h,pos,fuel,policy,q)==real(body,h,pos,fuel,policy,actual),
    decreases fuel,
{
    if fuel>0 && policy(h).is_some() {
        let end=actual(h);
        let tail_h=h.push(body.subrange(pos as int,end as int));
        let tail=reference(body,tail_h,end,(fuel-1) as nat,policy,actual);
        let xs=reference(body,h,pos,fuel,policy,actual);
        assert(q[0]==xs[0]);
        assert forall|i:int| 0<=i<tail.len() implies q[i+1]==#[trigger] tail[i] by {
            assert(q.take(xs.len() as int)[i+1]==xs[i+1]);
        }
        assert(q.drop_first().take(tail.len() as int) =~= tail);
        same_history(body,tail_h,end,(fuel-1) as nat,policy,actual,q.drop_first());
    }
}

pub proof fn path_length(p:nat,b:nat,used:nat,t:nat)
    ensures quotas(p,b,used,t).len()==p,
    decreases p+b,
{
    if p>0 {
        if b==0 || t<tickets((p-1) as nat,b) { path_length((p-1) as nat,b,used,t); }
        else {path_length(p,(b-1) as nat,used+1,(t-tickets((p-1) as nat,b)) as nat);}
    }
}

// Runtime private port. An outer scheduler supplies cumulative quotas, and
// the caller supplies a capacity. Neither needs access to the retained bytes.
pub fn read_prefix<'a>(body: &'a [u8], pos: &mut usize, quota: usize, capacity: usize)
    -> (chunk: &'a [u8])
    requires *old(pos)<=body.len(), *old(pos)<=quota,
    ensures ({
        let end=smaller(smaller(quota as nat,body@.len()),*old(pos) as nat+capacity as nat);
        &&& *final(pos)==end
        &&& chunk@==body@.subrange(*old(pos) as int,end as int)
    }),
{
    let start=*pos;
    let limit=quota.min(body.len());
    let count=capacity.min(limit-start);
    *pos=start+count;
    &body[start..*pos]
}

pub proof fn matching_ticket(body:Seq<u8>,fuel:nat,policy:Next,actual:Actual) -> (t:nat)
    requires body.len()<=256, valid(body,Seq::empty(),0,fuel,policy,actual),
    ensures t<tickets(fuel,256),
            simulate(body,Seq::empty(),0,fuel,policy,quotas(fuel,256,0,t)) ==
            real(body,Seq::empty(),0,fuel,policy,actual),
{
    let h=Seq::empty();
    reference_bounds(body,h,0,fuel,policy,actual);
    let t=cover(reference(body,h,0,fuel,policy,actual),fuel,256,0);
    path_length(fuel,256,0,t);
    same_history(body,h,0,fuel,policy,actual,quotas(fuel,256,0,t));
    t
}

}
