pub mod acquired_issuer_handoff {
use super::*;
use super::issuer_handoff::{self as h,Ticket,Experiment,Seen};
use super::issuer_overlap::project;
use super::issuance_coupling::{self as ic,Log};
use super::issuance_refinement::{self as ir,VisibleEvent};
use super::issuance_law as law;
use super::issuer_likelihood as l;
use super::issuer_sampler_bound as sb;
use super::public_issuer_sampler::{self as ps,Table};
use multi_context::{self as mc,PublicAttempt,End};
use public_context::{self as pc,Issuer};
use packet_environment::{PacketPort,Wire};
use packet_reduction::{Seed,Sealed};
use query_driver::{Driver,Snapshot,PublicQueue,Call};
use confined_boundary::finite_oracle::{Law,weight,power};
verus! {

pub enum SetupItem { Attempt(PublicAttempt), End(End) }
pub open spec fn setup(xs:Seq<PublicAttempt>,end:End)->Seq<SetupItem>{
    xs.map(|_:int,a:PublicAttempt|SetupItem::Attempt(a)).push(SetupItem::End(end))
}
/// This source adapter hands off only after a nonempty, all-ready acquisition.
pub open spec fn opens(xs:Seq<PublicAttempt>,end:End)->bool{
    end!=End::Terminal && xs.len()>0 && xs.last().result==mc::ResultCode::Ready
}
pub struct Retained<G>{
    pub snapshot:Snapshot,pub calls:Seq<Call>,pub invocations:Seq<Wire>,pub challenger:Seed<G>,
    pub challenges:Seq<[u8;32]>,pub issuer_activity:Seq<pc::IssueEvent>,
}

/// Read the issuer label, full public attempt path and retained source objects from one actual call.
pub fn acquire<I:Issuer,P:PacketPort,S:mc::Policy,K>(
    policy:&S,provider:&mut I,book:&mut pc::Challenges,d:&mut Driver,q:&mut PublicQueue,port:&mut Sealed<P>,
    limit:usize,seed:Ghost<K>,
)->(out:(mc::Transcript,Ghost<Ticket<K,SetupItem,Retained<P::State>>>))
    requires old(d).valid(),old(d).snapshot().accounts(old(q).calls@),
        old(q).calls@==pc::named(old(port).invocations()),old(port).state().words.len()>=mc::reserve(limit as nat),
    ensures ({
        let t=out.0;let xs=mc::public(t.attempts@);let row=out.1@;
        &&& ir::legal_history::<I>(xs) && mc::policy_path(policy,&t,limit as nat)
        &&& mc::post::<P>(&t,limit as nat,old(d).snapshot(),old(q).calls@,old(port).invocations(),old(port).state(),
            final(d).snapshot(),final(q).calls@,final(port).invocations(),final(port).state())
        &&& row.issuer==ic::source::<I>(xs) && row.seed==seed@ && row.prelude==setup(xs,t.end)
        &&& ir::view(final(provider).activity())==ir::view(old(provider).activity())+ic::flatten(row.issuer)
        &&& row.live.is_some()==opens(xs,t.end)
        &&& row.live matches Some(z) ==> z.snapshot==final(d).snapshot() && z.calls==final(q).calls@ &&
            z.invocations==final(port).invocations() && z.challenger==final(port).state() &&
            z.challenges==final(book).seen@ && z.issuer_activity==final(provider).activity()
    }),
{
    let t=mc::run(policy,provider,book,d,q,port,limit);
    let ghost xs=mc::public(t.attempts@);proof {ic::original::<I>(xs);}
    let ghost kept=Retained{snapshot:d.snapshot(),calls:q.calls@,invocations:port.invocations(),
        challenger:port.state(),challenges:book.seen@,issuer_activity:provider.activity()};
    let ghost ticket=Ticket{issuer:ic::source::<I>(xs),seed:seed@,prelude:setup(xs,t.end),
        live:if opens(xs,t.end){Some(kept)}else{None}};
    (t,Ghost(ticket))
}

pub type Tail<K,V,Q>=(K,Seq<V>,Option<Q>);
pub open spec fn put<K,V,Q>(w:Log,tail:Tail<K,V,Q>)->Ticket<K,V,Q>{
    Ticket{issuer:w,seed:tail.0,prelude:tail.1,live:tail.2}
}

/// General typed issuer, including no-query attempts which can still change provider state.
/// The public end marker and optional additional suffix state come from the supplied run.
pub open spec fn provider_ticket<I:Issuer,F,U,C,K,Q>(x:ic::Trial<F,U,C>,p:ic::Provider<F,U,C>,
    k:K,end:End,extra:Option<Q>)->Ticket<K,SetupItem,(F,Q)> {
    let s=ic::simulated::<I,F,U,C>(x,p,x.public.len());
    Ticket{issuer:s.1,seed:k,prelude:setup(x.public,end),live:
        if opens(x.public,end) {match extra {Some(q)=>Some((s.0,q)),None=>None}}else{None}}
}

pub proof fn provider_path<I:Issuer,F,U,C,K,Q>(x:ic::Trial<F,U,C>,p:ic::Provider<F,U,C>,
    k:K,end:End,extra:Option<Q>)
    requires x.public.len()<=x.private.len(),x.public.len()<=x.coins.len(),
    ensures ({
        let row=provider_ticket::<I,F,U,C,K,Q>(x,p,k,end,extra);
        let result=ir::replay::<I,F,U,C>(x.initial,p,x.public,x.private,x.coins,x.public.len());
        &&& ic::flatten(row.issuer)==result.1 && row.prelude==setup(x.public,end)
        &&& row.live.is_some()==(opens(x.public,end) && extra.is_some())
        &&& row.live matches Some(v) ==> v.0==result.0 && Some(v.1)==extra
    }),
{ic::ideal_path::<I,F,U,C>(x,p,x.public.len());}

/// The tail can correlate with every simulator coin. Its law must come from the same run.
pub open spec fn simulated<K,V,Q>(table:Table,n:nat,f:spec_fn(Seq<u8>)->Tail<K,V,Q>)->Law<Ticket<K,V,Q>>{
    l::uniform(n,|t:Seq<u8>|put(ps::run(table,Seq::empty(),t),f(t)))
}
pub proof fn project_append<X,Y>(a:Law<X>,b:Law<X>,f:spec_fn(X)->Y)
    ensures project(a+b,f)==project(a,f)+project(b,f),decreases b.len(),
{
    if b.len()>0 {
        assert((a+b).drop_last() =~= a+b.drop_last());project_append(a,b.drop_last(),f);
        assert((a+b).last()==b.last());
        assert((project(a,f)+project(b,f)).drop_last() =~= project(a,f)+project(b.drop_last(),f));
        assert((project(a,f)+project(b,f)).last()==(f(b.last().0),b.last().1));
        assert(project(a+b,f) =~= project(a,f)+project(b,f));
    } else {assert(a+b =~= a);assert(project(a,f)+project(b,f) =~= project(a,f));}
}

proof fn forest_map<X,Y>(n:nat,k:nat,f:spec_fn(Seq<u8>)->X,g:spec_fn(X)->Y)
    ensures project(l::forest(n,k,f),g)==l::forest(n,k,|xs:Seq<u8>|g(f(xs))),decreases n,k,
{
    let c=|xs:Seq<u8>|g(f(xs));
    if n==0 {
        let v:Law<X>=seq![(f(Seq::empty()),1nat)];
        assert(v.len()==1 && v.last()==(f(Seq::empty()),1nat));
        assert(v.drop_last() =~= Seq::empty());
        assert(project(v.drop_last(),g)==Seq::<(Y,nat)>::empty());
        assert(project(v,g)==project(v.drop_last(),g).push((g(v.last().0),v.last().1)));
        assert(project(v,g) =~= seq![(c(Seq::empty()),1nat)]);
    } else if k>0 {
        let i=(k-1) as nat;let z=l::prepend(f,i);
        forest_map(n,i,f,g);forest_map((n-1) as nat,256,z,g);
        project_append(l::forest(n,i,f),l::forest((n-1) as nat,256,z),g);
        assert((|xs:Seq<u8>|g(z(xs))) =~= l::prepend(c,i));
    }
}

pub proof fn sampler<K,V,Q,S,C,P,U,A,E>(a:Law<Ticket<K,V,Q>>,table:Table,n:nat,f:spec_fn(Seq<u8>)->Tail<K,V,Q>,
    ex:Experiment<K,V,Q,S,C,P,U,A,E>,test:spec_fn(Seen<K,E>)->bool)
    ensures ({
        let b=simulated(table,n,f);let d=h::ledger(a,b,ex);let aw=project(a,|z:Ticket<K,V,Q>|z.issuer);
        let bw=project(b,|z:Ticket<K,V,Q>|z.issuer);
        let saved=sb::certificate(table,aw,weight(a),n,aw);
        &&& bw==l::distribution(table,Seq::empty(),n) && weight(b)==power(256,n)
        &&& d.claims+d.responses+saved==weight(a)*power(256,n)
        &&& law::variation(project(a,|z:Ticket<K,V,Q>|ex.final_cut(z)),
                           project(b,|z:Ticket<K,V,Q>|ex.final_cut(z)))==d.public_gap()
        &&& -d.prefix_bound()<=law::score(project(a,|z:Ticket<K,V,Q>|ex.final_cut(z)),
                          project(b,|z:Ticket<K,V,Q>|ex.final_cut(z)),test)<=d.prefix_bound()
    }),
{
    let b=simulated(table,n,f);let raw=|z:Ticket<K,V,Q>|z.issuer;
    let aw=project(a,raw);let bw=project(b,raw);
    let make=|xs:Seq<u8>|put(ps::run(table,Seq::empty(),xs),f(xs));
    forest_map(n,256,make,raw);
    assert((|xs:Seq<u8>|raw(make(xs))) =~= (|xs:Seq<u8>|ps::run(table,Seq::empty(),xs)));
    l::population(n,make);l::population(n,|xs:Seq<u8>|ps::run(table,Seq::empty(),xs));
    law::mapped(a,raw,|_:Log|false);
    ic::exact(aw,bw);law::covered_mass(aw,bw);
    sb::agrees(table,aw,weight(a),n,aw);
    h::exact(a,b,ex,test);
}

/// The table-run word is also the word of the reached typed functionality on the existing
/// public-directive domain; skipping a query in the original setup never invents an event.
pub proof fn typed<I:Issuer,U>(table:Table,t:ic::Trial<Log,U,u8>,n:nat)
    requires n<=t.public.len(),n<=t.private.len(),n<=t.coins.len(),t.initial.len()==0,
        forall|i:int|0<=i<n ==> #[trigger] sb::follows::<I,U>(table,t,i),
    ensures ({
        let w=ps::run(table,Seq::empty(),t.coins.take(n as int));
        let s=ic::simulated::<I,Log,U,u8>(t,ps::provider::<U>(table),n);
        &&& s==(w,w)
        &&& ir::replay::<I,Log,U,u8>(t.initial,ps::provider::<U>(table),t.public,t.private,t.coins,n).1==ic::flatten(w)
    }),
{
    sb::original_simulator::<I,U>(table,t,n);sb::scheduled::<I,U>(table,t,n);
    let w=ps::run(table,Seq::empty(),t.coins.take(n as int));
    let q=sb::queried::<I,U>(table,t,n);ic::lossless(w);ic::lossless(q);
    assert(t.initial =~= Seq::empty());
}
}
}
