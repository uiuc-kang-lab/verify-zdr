use vstd::prelude::*;
use crate::{
    application::{self, Source}, composition::Transport, coverage::{self, Group, Row},
    effects::measured_prelude::Run, finite_oracle as dist, issuer::{Issuer, Issuance, Return},
    mass, nitro_client::{Authority, Initiator}, setup,
};

verus! {

pub struct Candidate<T: Transport> {
    pub earlier: Seq<Return>,
    pub run: Run<T>,
}

pub enum Bucket { Outside, Unmatched, Earlier, Stopped, Retained }

pub open spec fn at_cut<I: Issuer, A: Authority, T: Transport>(x: Row, c: Candidate<T>) -> bool {
    &&& c.run.joined::<I,A>()
    &&& application::ordered::<I,A>(x.at_draw,c.earlier,c.run.cap())
    &&& x.returned == application::append(c.earlier, c.run.cap())
    &&& x.at_test == c.run.cap().after
}

// Count a local retained witness whenever the actual matched run supplies one.
// A different earlier return with the same key can also be a valid witness.
pub open spec fn prefer_local(retained:bool, stopped:bool) -> Bucket {
    if retained { Bucket::Retained } else if stopped { Bucket::Stopped } else { Bucket::Earlier }
}

pub proof fn preference(retained:bool, stopped:bool)
    ensures (prefer_local(retained,stopped) is Retained) == retained,
        (prefer_local(retained,stopped) is Stopped) == (!retained && stopped),
        (prefer_local(retained,stopped) is Earlier) == (!retained && !stopped),
{}

#[verifier::opaque]
pub open spec fn bucket<I: Issuer, A: Authority, N: Initiator, T: Transport>(
    before: Seq<Issuance>, x: Row, candidate: Option<Candidate<T>>,
) -> Bucket {
    if mass::online::<I,A,N>(before,x) == 0 { Bucket::Outside }
    else if candidate is None || !at_cut::<I,A,T>(x,candidate.unwrap()) { Bucket::Unmatched }
    else {
        let c = candidate.unwrap();
        prefer_local(application::assigned::<I,A,T>(Source::LocalRetained,c.earlier,x,c.run),
                     application::assigned::<I,A,T>(Source::LocalStopped,c.earlier,x,c.run))
    }
}

pub proof fn ownership<I: Issuer, A: Authority, N: Initiator, T: Transport>(
    before: Seq<Issuance>, x: Row, candidate: Option<Candidate<T>>,
)
    requires coverage::admissible::<I,A,N>(before,x),
    ensures ({
        let b = bucket::<I,A,N,T>(before,x,candidate);
        let c = candidate.unwrap();
        &&& (b is Outside) == (mass::online::<I,A,N>(before,x) == 0)
        &&& (candidate is Some && at_cut::<I,A,T>(x,c) && mass::online::<I,A,N>(before,x)==1
                && application::assigned::<I,A,T>(Source::LocalRetained,c.earlier,x,c.run)) ==> b is Retained
        &&& (b is Retained) ==> at_cut::<I,A,T>(x,c)
            && application::assigned::<I,A,T>(Source::LocalRetained,c.earlier,x,c.run)
        &&& (b is Stopped) ==> at_cut::<I,A,T>(x,c)
            && application::assigned::<I,A,T>(Source::LocalStopped,c.earlier,x,c.run)
        &&& (b is Earlier) ==> at_cut::<I,A,T>(x,c)
            && exists |j:int| #[trigger] application::assigned::<I,A,T>(Source::Earlier(j),c.earlier,x,c.run)
        &&& (b is Unmatched) ==> candidate is None || !at_cut::<I,A,T>(x,c)
    }),
{
    reveal(bucket);
    if mass::online::<I,A,N>(before,x) == 1 && candidate is Some {
        let c = candidate.unwrap();
        if at_cut::<I,A,T>(x,c) {
            coverage::bound_witness::<I,A,N>(before,x);
            let s = application::fresh_to_responder::<I,A,N,T>(before,c.earlier,x,c.run);
            if let Source::Earlier(j) = s {
                assert(application::assigned::<I,A,T>(Source::Earlier(j),c.earlier,x,c.run));
            }
        }
    }
}

pub struct Counts { pub unmatched: nat, pub earlier: nat, pub stopped: nat, pub retained: nat }
pub open spec fn empty() -> Counts { Counts {unmatched:0, earlier:0, stopped:0, retained:0} }
pub open spec fn sum(c: Counts) -> nat { c.unmatched + c.earlier + c.stopped + c.retained }
pub open spec fn add(a: Counts, b: Counts) -> Counts {
    Counts {unmatched:a.unmatched+b.unmatched, earlier:a.earlier+b.earlier,
            stopped:a.stopped+b.stopped, retained:a.retained+b.retained}
}
pub open spec fn record(b: Bucket, w: nat) -> Counts {
    Counts { unmatched: if b is Unmatched { w } else { 0 },
             earlier: if b is Earlier { w } else { 0 },
             stopped: if b is Stopped { w } else { 0 },
             retained: if b is Retained { w } else { 0 } }
}

pub open spec fn rows<I:Issuer,A:Authority,N:Initiator,T:Transport>(
    p:Seq<Issuance>, xs:dist::Law<Row>, lookup:spec_fn(int)->Option<Candidate<T>>,
) -> Counts decreases xs.len() {
    if xs.len() == 0 { empty() } else {
        let (x,w) = xs.last();
        let b = bucket::<I,A,N,T>(p,x,lookup(xs.len() - 1));
        add(rows::<I,A,N,T>(p,xs.drop_last(),lookup),record(b,w))
    }
}

proof fn credited_bit<I:Issuer,A:Authority,N:Initiator,T:Transport>(
    p:Seq<Issuance>, x:Row, c:Option<Candidate<T>>,
)
    ensures mass::online::<I,A,N>(p,x) <= 1,
        (bucket::<I,A,N,T>(p,x,c) is Outside) == (mass::online::<I,A,N>(p,x)==0),
{ reveal(bucket); }

proof fn contribution(old:Counts, b:Bucket, w:nat, bit:nat)
    requires bit<=1, (b is Outside) == (bit==0),
    ensures sum(add(old,record(b,w))) == sum(old) + w*bit,
{
    match b {
        Bucket::Outside => { assert(bit==0); },
        Bucket::Unmatched => { assert(bit==1); },
        Bucket::Earlier => { assert(bit==1); },
        Bucket::Stopped => { assert(bit==1); },
        Bucket::Retained => { assert(bit==1); },
    }
}

proof fn row_sum<I:Issuer,A:Authority,N:Initiator,T:Transport>(
    p:Seq<Issuance>, xs:dist::Law<Row>, lookup:spec_fn(int)->Option<Candidate<T>>,
)
    ensures sum(rows::<I,A,N,T>(p,xs,lookup)) == dist::expectation(xs, |x:Row| mass::online::<I,A,N>(p,x)),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let prev = xs.drop_last();
        let old = rows::<I,A,N,T>(p,prev,lookup);
        let (x,w) = xs.last();
        let candidate = lookup(xs.len() - 1);
        let b = bucket::<I,A,N,T>(p,x,candidate);
        let f = |x:Row| mass::online::<I,A,N>(p,x);
        row_sum::<I,A,N,T>(p,prev,lookup);
        credited_bit::<I,A,N,T>(p,x,candidate);
        contribution(old,b,w,f(x));
        assert(dist::expectation(xs,f)==dist::expectation(prev,f)+w*f(x));
        assert(rows::<I,A,N,T>(p,xs,lookup)==add(old,record(b,w)));
    }
}

pub open spec fn population<I:Issuer,A:Authority,N:Initiator,T:Transport>(
    gs:Seq<Group>, lookup:spec_fn(int,int)->Option<Candidate<T>>,
) -> Counts decreases gs.len() {
    if gs.len() == 0 { empty() } else {
        let i = gs.len() - 1;
        let g = gs.last();
        add(population::<I,A,N,T>(gs.drop_last(),lookup),
            rows::<I,A,N,T>(g.before,g.rows,|j:int|lookup(i,j)))
    }
}

proof fn partition<I:Issuer,A:Authority,N:Initiator,T:Transport>(
    gs:Seq<Group>, lookup:spec_fn(int,int)->Option<Candidate<T>>,
)
    ensures sum(population::<I,A,N,T>(gs,lookup)) == mass::history_sum(gs,|g:Group|mass::credited::<I,A,N>(g)),
    decreases gs.len(),
{
    if gs.len() > 0 {
        let i = gs.len() - 1;
        let g = gs.last();
        partition::<I,A,N,T>(gs.drop_last(),lookup);
        row_sum::<I,A,N,T>(g.before,g.rows,|j:int|lookup(i,j));
    }
}

pub open spec fn remaining(k:nat, u:nat, b:nat, s:nat) -> nat {
    if k > u+b+s { (k-u-b-s) as nat } else { 0 }
}

pub proof fn retained_floor(c:Counts, k:nat, u:nat, b:nat, s:nat)
    requires k<=sum(c), c.unmatched<=u, c.earlier<=b, c.stopped<=s,
    ensures remaining(k,u,b,s)<=c.retained,
{}

pub proof fn required_retained<I:Issuer,A:Authority,N:Initiator,T:Transport>(
    real_rows:dist::Law<setup::Trial>, gs:Seq<Group>, lookup:spec_fn(int,int)->Option<Candidate<T>>,
    num:nat, den:nat, u:nat, b:nat, s:nat,
)
    requires dist::weight(real_rows)>0, mass::history_sum(gs,|g:Group|mass::total(g))>0, den>0,
        forall|j:int| 0<=j<gs.len() ==> #[trigger] coverage::valid_group::<I,A,N>(gs[j]),
        ({let r=dist::weight(real_rows); let i=mass::history_sum(gs,|g:Group|mass::total(g));
            let x=setup::pass_mass(real_rows)*i; let y=mass::history_sum(gs,|g:Group|mass::passed(g))*r;
            (if x>y {x-y} else {y-x})*den<=num*r*i}),
        ({let c=population::<I,A,N,T>(gs,lookup); c.unmatched<=u && c.earlier<=b && c.stopped<=s}),
    ensures ({
        let r=dist::weight(real_rows); let i=mass::history_sum(gs,|g:Group|mass::total(g));
        let e=mass::history_sum(gs,|g:Group|mass::exceptions::<A,N>(g));
        let h=mass::history_sum(gs,|g:Group|mass::archived(g));
        let cap=mass::history_sum(gs,|g:Group|mass::limit(g));
        let a=setup::pass_mass(real_rows); let c=population::<I,A,N,T>(gs,lookup);
        &&& remaining(mass::required(r,a,i,num,den,h+e),u,b,s)<=c.retained
        &&& remaining(mass::required(r,a,i,num,den,cap+e),u,b,s)<=c.retained
    }),
{
    mass::necessary_fresh_mass::<I,A,N>(real_rows,gs,num,den);
    partition::<I,A,N,T>(gs,lookup);
    let c = population::<I,A,N,T>(gs,lookup);
    let r = dist::weight(real_rows);
    let i = mass::history_sum(gs,|g:Group|mass::total(g));
    let a = setup::pass_mass(real_rows);
    let e = mass::history_sum(gs,|g:Group|mass::exceptions::<A,N>(g));
    let h = mass::history_sum(gs,|g:Group|mass::archived(g));
    let cap = mass::history_sum(gs,|g:Group|mass::limit(g));
    retained_floor(c,mass::required(r,a,i,num,den,h+e),u,b,s);
    retained_floor(c,mass::required(r,a,i,num,den,cap+e),u,b,s);
}

}
