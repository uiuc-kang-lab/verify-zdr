//! Lift a coupling on returned wire bytes to a stopped test on full response rows.
use crate::adaptive_law::{self as law, Missing, Pair, Pairs, Test, Ticket, Tickets};
use crate::{horizon, round_law::Row, tape_law as tape, ticket_pairing as pairing};
use crate::interval_policy as interval;
use confined_boundary::client::Primitives;
#[cfg(verus_keep_ghost)]
use committed_application::response_observation_bound as obs;
use vstd::prelude::*;

verus! {

// Outer None is unresolved. Some(None) completed without an addressed read.
// Some(Some(empty)) completed an addressed read returning zero bytes.
pub type Key = Option<Option<Seq<u8>>>;

pub open spec fn key<S>()->spec_fn(Ticket<S,Row>)->Key {
    |t:Ticket<S,Row>|match t.1 {
        None=>None,
        Some(row)=>Some(match row.0 {None=>None,Some(read)=>Some(read.2)}),
    }
}

pub open spec fn couple<L,R>(l:Tickets<L,Row>,r:Tickets<R,Row>)->Pairs<L,R,Row> {
    |x:L,y:R,h:Seq<Row>|pairing::by_key(l(x,h),r(y,h),key::<L>(),key::<R>())
}

pub open spec fn common<L,R>(p:Pair<L,R,Row>)->bool {
    (key::<L>())(p.0).is_some() && (key::<L>())(p.0)==(key::<R>())(p.1)
}

// These are the remaining observer-visible coordinates, on the same two tickets.
pub open spec fn marks(r:Row)->(Option<(usize,usize)>,(Option<usize>,Option<(nat,Seq<u8>)>)) {
    (match r.0 {None=>None,Some(read)=>Some((read.0,read.1))},r.1)
}

pub open spec fn residual<L,R>(p:Pair<L,R,Row>)->bool {
    common(p) && marks(p.0.1.unwrap())!=marks(p.1.1.unwrap())
}

pub open spec fn count_common<L,R>(ps:Seq<Pair<L,R,Row>>)->nat {
    law::sum(ps,|p:Pair<L,R,Row>|if common(p){1nat}else{0nat})
}

pub open spec fn count_residual<L,R>(ps:Seq<Pair<L,R,Row>>)->nat {
    law::sum(ps,|p:Pair<L,R,Row>|if residual(p){1nat}else{0nat})
}

pub proof fn partition<L,R>(ps:Seq<Pair<L,R,Row>>)
    ensures count_common(ps)==horizon::overlaps(ps)+count_residual(ps),
    decreases ps.len(),
{
    if ps.len()>0 {
        partition(ps.drop_last());
        let p=ps.last();
        if common(p) {
            let a=p.0.1.unwrap();let b=p.1.1.unwrap();
            if marks(a)==marks(b) {assert(a==b);}
        }
    }
}

// At a common wire projection the tickets still carry their separate successors.
pub proof fn per_prefix<L,R>(xs:Seq<Ticket<L,Row>>,ys:Seq<Ticket<R,Row>>,bytes:Option<Seq<u8>>)
    requires xs.len()==ys.len(),
    ensures ({
        let a=key::<L>();let b=key::<R>();let p=pairing::by_key(xs,ys,a,b);
        let cx=pairing::count(xs,a,Some(bytes));let cy=pairing::count(ys,b,Some(bytes));
        pairing::matches(p,a,b,Some(bytes))==if cx<=cy{cx}else{cy}
    }),
{
    pairing::maximal(xs,ys,key::<L>(),key::<R>(),Some(bytes));
}

// A fixed short read returns either its common published prefix or empty.
// Use populations from that same call, including all withheld publications.
pub open spec fn two_values<S>(xs:Seq<Ticket<S,Row>>,yes:Key,no:Key)->bool {
    forall|i:int|0<=i<xs.len() ==> (key::<S>())(#[trigger] xs[i])==yes || (key::<S>())(xs[i])==no
}

proof fn binary_counts<S>(xs:Seq<Ticket<S,Row>>,yes:Key,no:Key)
    requires yes!=no,two_values(xs,yes,no),
    ensures pairing::count(xs,key::<S>(),yes)+pairing::count(xs,key::<S>(),no)==xs.len(),
        law::sum(xs,|v:Ticket<S,Row>|if (key::<S>())(v)!=yes && (key::<S>())(v)!=no{1nat}else{0nat})==0,
    decreases xs.len(),
{
    if xs.len()>0 {
        let prev=xs.drop_last();
        assert forall|i:int|0<=i<prev.len() implies (key::<S>())(#[trigger] prev[i])==yes || (key::<S>())(prev[i])==no by {
            assert(prev[i]==xs[i]);
        }
        binary_counts(prev,yes,no);
        assert(xs.last()==xs[xs.len()-1]);
    }
}

proof fn binary_matches<L,R>(ps:Seq<Pair<L,R,Row>>,yes:Key,no:Key)
    requires yes!=no, yes.is_some(), no.is_some(),
        law::sum(ps,|v:Pair<L,R,Row>|if (key::<L>())(v.0)!=yes && (key::<L>())(v.0)!=no{1nat}else{0nat})==0,
    ensures count_common(ps)==pairing::matches(ps,key::<L>(),key::<R>(),yes)
        +pairing::matches(ps,key::<L>(),key::<R>(),no),
    decreases ps.len(),
{
    if ps.len()>0 {binary_matches(ps.drop_last(),yes,no);}
}

pub proof fn binary_publication<L,R>(xs:Seq<Ticket<L,Row>>,ys:Seq<Ticket<R,Row>>,prefix:Seq<u8>)
    requires xs.len()==ys.len(),prefix.len()>0,
        two_values(xs,Some(Some(prefix)),Some(Some(Seq::empty()))),
        two_values(ys,Some(Some(prefix)),Some(Some(Seq::empty()))),
    ensures ({
        let a=key::<L>();let b=key::<R>();let yes=Some(Some(prefix));
        let x=pairing::count(xs,a,yes);let y=pairing::count(ys,b,yes);
        let p=pairing::by_key(xs,ys,a,b);
        count_common(p)+(if x>=y{(x-y) as nat}else{(y-x) as nat})==xs.len()
    }),
{
    let yes=Some(Some(prefix));let no=Some(Some(Seq::<u8>::empty()));
    let a=key::<L>();let b=key::<R>();let ps=pairing::by_key(xs,ys,a,b);
    binary_counts(xs,yes,no);binary_counts(ys,yes,no);
    let invalid=|v:Ticket<L,Row>|if a(v)!=yes && a(v)!=no{1nat}else{0nat};
    pairing::by_key_marginals(xs,ys,a,b,invalid,|_:Ticket<R,Row>|0nat);
    assert(invalid =~= (|v:Ticket<L,Row>|if (key::<L>())(v)!=yes && (key::<L>())(v)!=no{1nat}else{0nat}));
    assert(law::sum(xs,invalid)==0);
    assert(law::sum(ps,|z:Pair<L,R,Row>|invalid(z.0))==0);
    assert((|z:Pair<L,R,Row>|invalid(z.0)) =~= (|z:Pair<L,R,Row>|if (key::<L>())(z.0)!=yes && (key::<L>())(z.0)!=no{1nat}else{0nat}));
    binary_matches(ps,yes,no);
    per_prefix(xs,ys,Some(prefix));per_prefix(xs,ys,Some(Seq::empty()));
}

// On a genuine sampled interval cut, publication identifies the binary category.
// The other marks are recovered from exactly that cut, including an addressed delivery.
pub proof fn interval_keys<C:Primitives,H:owned_application::Checkpoint,K:committed_application::Checkpoint,L,R>(
    source:interval::Source<H>,target:interval::Chosen<K>,left:L,right:R,s:usize,u:u32,cap:u32,k:usize)
    requires source.valid::<C>(s,u,cap,k),target.valid::<C>(s,u,cap,k),
        k<=2 || (k==3 && interval::size(u,cap)<=230),
    ensures ({
        let a=source.cut();let b=target.record().cut();
        let x=obs::left(a);let y=obs::right(b);let prefix=interval::prefix(0,k);
        let pair=((left,Some(x)),(right,Some(y)));
        &&& prefix.len()==k && k>0
        &&& (key::<L>())(pair.0)==Some(Some(if a.initial_header(){prefix}else{Seq::empty()}))
        &&& (key::<R>())(pair.1)==Some(Some(if b.initial_header(){prefix}else{Seq::empty()}))
        &&& common(pair)==(a.initial_header()==b.initial_header())
        &&& residual(pair)==(a.initial_header()==b.initial_header()
            && (a.poll!=b.poll || a.private()!=b.private()))
    }),
{
    crate::buckets::band_limits(u,cap);
    let z=interval::selected(u,cap,target.word());
    assert(z<interval::size(u,cap));
    interval::prefix_class(source.body(),0,k);interval::prefix_class(z,0,k);
    assert(interval::prefix(0,k).len()==k);
}

pub open spec fn certified<L,R>(p:Pairs<L,R,Row>,x:L,y:R,h:Seq<Row>,stop:Test<Row>,
    n:nat,wire:spec_fn(nat)->nat,other:spec_fn(nat)->nat,d:nat)->bool
    decreases d,
{
    d==0 || stop(h) || ({
        let ps=p(x,y,h);
        &&& ps.len()==n && count_common(ps)>=wire(d) && count_residual(ps)<=other(d)
        &&& forall|i:int|0<=i<ps.len() && horizon::agrees(#[trigger] ps[i]) ==>
            certified(p,ps[i].0.0,ps[i].1.0,h.push(ps[i].0.1.unwrap()),stop,n,wire,other,(d-1) as nat)
    })
}

pub open spec fn keep(wire:spec_fn(nat)->nat,other:spec_fn(nat)->nat)->spec_fn(nat)->nat {
    |j:nat|if wire(j)>other(j){(wire(j)-other(j)) as nat}else{0nat}
}

pub proof fn coverage<L,R>(p:Pairs<L,R,Row>,x:L,y:R,h:Seq<Row>,stop:Test<Row>,
    n:nat,wire:spec_fn(nat)->nat,other:spec_fn(nat)->nat,d:nat)
    requires certified(p,x,y,h,stop,n,wire,other,d),
    ensures horizon::covers(p,x,y,h,stop,n,keep(wire,other),d),
    decreases d,
{
    reveal(certified);reveal(horizon::covers);
    if d>0 && !stop(h) {
        let ps=p(x,y,h);partition(ps);
        assert forall|i:int|0<=i<ps.len() && horizon::agrees(#[trigger] ps[i]) implies
            horizon::covers(p,ps[i].0.0,ps[i].1.0,h.push(ps[i].0.1.unwrap()),
                stop,n,keep(wire,other),(d-1) as nat) by {
            coverage(p,ps[i].0.0,ps[i].1.0,h.push(ps[i].0.1.unwrap()),stop,n,wire,other,(d-1) as nat);
        }
    }
}

pub proof fn stopped_tapes<L,R>(l:Tickets<L,Row>,r:Tickets<R,Row>,x:L,y:R,h:Seq<Row>,
    stop:Test<Row>,test:Test<Row>,ml:Missing<L,Row>,mr:Missing<R,Row>,
    n:nat,wire:spec_fn(nat)->nat,other:spec_fn(nat)->nat,d:nat)
    requires n>0,forall|s:L,t:Seq<Row>| #[trigger] l(s,t).len()==n,
        forall|s:R,t:Seq<Row>| #[trigger] r(s,t).len()==n,
        forall|k:nat|0<k<=d ==> #[trigger] wire(k)<=n,
        certified(couple(l,r),x,y,h,stop,n,wire,other,d),
    ensures ({
        let a=tape::tally(n,d,|t:tape::Tape|tape::run(l,x,h,stop,test,ml,t));
        let b=tape::tally(n,d,|t:tape::Tape|tape::run(r,y,h,stop,test,mr,t));
        let saved=horizon::product(keep(wire,other),d);
        &&& a+saved<=b+law::volume(n,d)
        &&& b+saved<=a+law::volume(n,d)
    }),
{
    let p=couple(l,r);
    assert forall|a:L,b:R,t:Seq<Row>| #[trigger] law::columns(l(a,t),r(b,t),p(a,b,t),n) by {
        let xs=l(a,t);let ys=r(b,t);let ps=p(a,b,t);
        pairing::by_key_marginals(xs,ys,key::<L>(),key::<R>(),|_:Ticket<L,Row>|0nat,|_:Ticket<R,Row>|0nat);
        assert forall|f:spec_fn(Ticket<L,Row>)->nat| #[trigger] law::sum(xs,f)==law::sum(ps,|z:Pair<L,R,Row>|f(z.0)) by {
            pairing::by_key_marginals(xs,ys,key::<L>(),key::<R>(),f,|_:Ticket<R,Row>|0nat);
        }
        assert forall|f:spec_fn(Ticket<R,Row>)->nat| #[trigger] law::sum(ys,f)==law::sum(ps,|z:Pair<L,R,Row>|f(z.1)) by {
            pairing::by_key_marginals(xs,ys,key::<L>(),key::<R>(),|_:Ticket<L,Row>|0nat,f);
        }
    }
    tape::independent(l,x,h,stop,test,ml,n,d);
    tape::independent(r,y,h,stop,test,mr,n,d);
    law::stopped(l,r,p,x,y,stop,test,ml,mr,h,n,d);
    coverage(p,x,y,h,stop,n,wire,other,d);
    assert forall|k:nat|0<k<=d implies #[trigger] (keep(wire,other))(k)<=n by { assert(wire(k)<=n); }
    horizon::bounded(p,x,y,h,stop,n,keep(wire,other),d);
}
}
