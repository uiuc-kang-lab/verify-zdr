//! Replay the returned-value presence of the one-shot probe in the original game.
use crate::{atomic_publication as slot,joint as j,progress_forecast as t,
    progress_forecast_game as g,record_stopped_game as compact};
use crate::write_continuation::weighted;
use vstd::prelude::*;

verus! {
// A row can contain zero, one or many instructions. Stops can occur within
// any lifecycle stage. The batch is an analysis witness, hidden from the predictor.
pub open spec fn batch(s:u8,events:Seq<slot::Event>)->(u8,bool,bool) decreases events.len() {
    if events.len()==0 {(s,false,false)} else {
        let e=events.first();
        let (next,result)=slot::instruction(s,e);
        let (last,probe,hit)=batch(next,events.drop_first());
        (last,probe || e is Probe,hit || (result matches slot::Result::Sample(Some(_))))
    }
}

proof fn irreversible(s:u8,events:Seq<slot::Event>)
    ensures batch(s,events).1 ==> batch(s,events).0==3,
        batch(s,events).2 ==> batch(s,events).1,
        s==3 ==> batch(s,events).0==3 && !batch(s,events).2,
    decreases events.len(),
{
    if events.len()>0 {
        let (next,r)=slot::instruction(s,events.first());
        irreversible(next,events.drop_first());
    }
}

// count is the cumulative count of probes returning a value. The legal base
// must identify the row of the first exchange, if reached. A wake by itself
// does not establish this premise. Subsequent probes need no identification.
pub open spec fn sourced<H,O>(path:t::History<(H,O),nat>,steps:Seq<Seq<slot::Event>>,
    done:spec_fn(H,O)->bool,s:u8,seen:bool,count:nat)->bool decreases path.len() {
    path.len()==steps.len() && (path.len()==0 || ({
        let ((a,o),n)=path.first();
        let (next,probe,hit)=batch(s,steps.first());
        &&& !seen ==> done(a,o)==probe
        &&& n==count+(if hit {1nat} else {0nat})
        &&& sourced(path.drop_first(),steps.drop_first(),done,next,seen||probe,n)
    }))
}

pub open spec fn unreached<H,O>(path:t::History<(H,O),nat>,done:spec_fn(H,O)->bool)->bool
    decreases path.len(),
{
    path.len()==0 || (!done(path.first().0.0,path.first().0.1) && unreached(path.drop_first(),done))
}

// Both predictions fit when no opportunity is reached. On any other
// trajectory one private coin can choose a matching ticket for the whole epoch.
pub proof fn fit<H,O>(path:t::History<(H,O),nat>,steps:Seq<Seq<slot::Event>>,
    done:spec_fn(H,O)->bool,s:u8,seen:bool,count:nat)->(ticket:nat)
    requires sourced(path,steps,done,s,seen,count),count<=1,
        seen ==> s==3, !seen ==> count==0,
    ensures ticket<=1,seen ==> ticket==count,
        g::completion_path(path,done,seen,ticket),
        (!seen && unreached(path,done)) ==>
            g::completion_path(path,done,false,0) && g::completion_path(path,done,false,1),
    decreases path.len(),
{
    if path.len()==0 {return count;}
    let ((a,o),n)=path.first();
    let (next,probe,hit)=batch(s,steps.first());
    irreversible(s,steps.first());
    let ticket=fit(path.drop_first(),steps.drop_first(),done,next,seen||probe,n);
    ticket
}

pub proof fn certificate<S,C,F,M,H,T,B,D,L,O,U>(w:j::World<S,C,compact::Compact<O>,U,H>,
    p:j::Propose<M,H,T,D>,fun:j::Functionality<F,U,H,D,B,L>,b:j::Publish<M,H,D,L,T,O>,
    e:j::Env<compact::Compact<O>,U>,f:j::Host<compact::Compact<O>,H>,s:S,fs:F,ms:M,
    done:spec_fn(H,O)->bool,steps:Seq<Seq<slot::Event>>,lc:Seq<C>,rc:Seq<(B,T)>)
    requires g::residual(w,j::ideal(p,fun,b),e,f,s,(fs,ms),Seq::empty(),lc,rc),
        sourced(g::path(w,e,f,s,Seq::empty(),0,lc),steps,done,2,false,0),
    ensures ({
        let matches=|v:nat| j::run(w,e,f,s,Seq::empty(),lc)==j::run(
            j::ideal(g::completion_propose(p),fun,g::completion_publish(b,done,v)),e,f,(fs,(ms,false)),Seq::empty(),rc);
        &&& matches(0) || matches(1)
        &&& unreached(g::path(w,e,f,s,Seq::empty(),0,lc),done) ==> matches(0) && matches(1)
    }),
{
    let path=g::path(w,e,f,s,Seq::empty(),0,lc);
    let v=fit(path,steps,done,2,false,0);
    g::completion_replay(w,p,fun,b,e,f,s,fs,ms,Seq::empty(),done,false,v,lc,rc);
    if unreached(path,done) {
        g::completion_replay(w,p,fun,b,e,f,s,fs,ms,Seq::empty(),done,false,0,lc,rc);
        g::completion_replay(w,p,fun,b,e,f,s,fs,ms,Seq::empty(),done,false,1,lc,rc);
    }
}
// Without a public first-probe marker, a hidden hit is still a single
// increment across all stopped rows, regardless of the number of byte ops.
pub open spec fn physical<Q>(path:t::History<Q,nat>,steps:Seq<Seq<slot::Event>>,s:u8,count:nat)->bool
    decreases path.len(),
{
    path.len()==steps.len() && (path.len()==0 || ({
        let (next,_,hit)=batch(s,steps.first());
        let n=path.first().1;
        n==count+(if hit {1nat} else {0nat}) && physical(path.drop_first(),steps.drop_first(),next,n)
    }))
}

proof fn single_increment<Q>(path:t::History<Q,nat>,steps:Seq<Seq<slot::Event>>,s:u8,count:nat)
    requires physical(path,steps,s,count),count<=1,count==1 ==> s==3,
    ensures t::monotone(count,1,path),t::last_count(path)<=1,
    decreases path.len(),
{
    if path.len()>0 {
        let (next,_,hit)=batch(s,steps.first());
        irreversible(s,steps.first());
        single_increment(path.drop_first(),steps.drop_first(),next,path.first().1);
        if path.len()>1 {assert(path.last()==path.drop_first().last());}
    }
}
proof fn two_counts(k:nat)
    ensures t::ways(1,k)==k+1,t::ways(0,k)==1,
    decreases k,
{
    reveal_with_fuel(t::ways,2);
    if k>0 {
        let prev=(k-1) as nat;
        two_counts(prev);
        assert(t::ways(0,k)==1);
        assert(t::ways(1,k)==t::ways(1,prev)+t::ways(0,k));
    }
}

// With no hit the matching ticket interval starts at zero. This also
// identifies where to place surplus fixed-width random words.
proof fn zero_block<Q>(h:t::History<Q,nat>,v:t::History<Q,nat>,budget:nat)
    requires t::last_count(h)==0,forall|i:int| 0<=i<v.len() ==> (#[trigger] v[i]).1==0,
    ensures t::base(h,v,t::count_menu(1),t::capacity(1,budget))==0,
    decreases v.len(),
{
    if v.len()>0 {
        let (q,r)=v.first();let rest=v.drop_first();let next=h.push((q,r));
        assert forall|i:int| 0<=i<rest.len() implies (#[trigger] rest[i]).1==0 by {
            assert(rest[i]==v[i+1]);
        }
        zero_block(next,rest,budget);
        let rows=t::count_menu(1)(h,q);
        assert(rows =~= seq![0nat,1nat]);
        let i=choose|i:int| 0<=i<rows.len() && rows[i]==r;
        assert(i==0);
        assert(rows.take(i).len()==0);
    }
}
proof fn no_increase<Q>(path:t::History<Q,nat>)
    requires t::monotone(0,1,path),t::last_count(path)==0,
    ensures forall|i:int| 0<=i<path.len() ==> (#[trigger] path[i]).1==0,
    decreases path.len(),
{
    if path.len()>0 {
        last_at_least(path.first().1,path.drop_first());
        if path.len()>1 {assert(path.last()==path.drop_first().last());}
        assert(path.first().1==0);
        no_increase(path.drop_first());
        assert forall|i:int| 0<=i<path.len() implies (#[trigger] path[i]).1==0 by {
            if i>0 {assert(path[i]==path.drop_first()[i-1]);}
        }
    }
}
proof fn last_at_least<Q>(low:nat,p:t::History<Q,nat>)
    requires t::monotone(low,1,p),
    ensures p.len()>0 ==> low<=t::last_count(p),
    decreases p.len(),
{
    if p.len()>1 {
        last_at_least(p.first().1,p.drop_first());
        assert(p.last()==p.drop_first().last());
    }
}

pub proof fn hidden_probe<S,C,F,M,H,T,B,D,L,O,U>(w:j::World<S,C,compact::Compact<O>,U,H>,
    p:j::Propose<M,H,T,D>,fun:j::Functionality<F,U,H,D,B,L>,b:j::Publish<M,H,D,L,T,O>,
    e:j::Env<compact::Compact<O>,U>,f:j::Host<compact::Compact<O>,H>,s:S,fs:F,ms:M,
    budget:nat,steps:Seq<Seq<slot::Event>>,lc:Seq<C>,rc:Seq<(B,T)>)
    requires g::residual(w,j::ideal(p,fun,b),e,f,s,(fs,ms),Seq::empty(),lc,rc),
        steps.len()<=budget,physical(g::path(w,e,f,s,Seq::empty(),0,lc),steps,2,0),
    ensures ({
        let v=g::path(w,e,f,s,Seq::empty(),0,lc);
        let h=Seq::<((H,O),nat)>::empty();let menu=t::count_menu(1);let cap=t::capacity(1,budget);
        let lo=t::base(h,v,menu,cap);
        let width=if t::last_count(v)==0 {budget+1-steps.len()} else {1int};
        &&& 1<=width && lo+width<=budget+1
        &&& t::last_count(v)==0 ==> lo==0
        &&& forall|i:nat| i<width ==> j::run(w,e,f,s,Seq::empty(),lc)==j::run(
            j::ideal(g::propose(p),fun,g::publish(b,menu,cap)),e,f,
            (fs,(ms,h,#[trigger] g::offset(lo,i))),Seq::empty(),rc)
    }),
{
    let v=g::path(w,e,f,s,Seq::empty(),0,lc);
    single_increment(v,steps,2,0);
    if t::last_count(v)==0 {
        no_increase(v);
        zero_block(Seq::empty(),v,budget);
    }
    two_counts(budget);two_counts((budget-steps.len()) as nat);
    g::certificate(w,p,fun,b,e,f,s,fs,ms,1,budget,lc,rc);
}

// Admissible linearizations for the support-only lower bound. Each public
// row key is the same; k=end represents no successful consume by the stop.
pub open spec fn schedule(i:nat,end:nat,k:nat)->Seq<Seq<slot::Event>>
    decreases end-i,
{
    if i>=end {Seq::empty()} else {
        let ops=if i==k {seq![slot::Event::Publish(1),slot::Event::Probe]} else {Seq::empty()};
        seq![ops]+schedule(i+1,end,k)
    }
}
pub open spec fn pattern(i:nat,end:nat,k:nat)->t::History<(),nat>
    decreases end-i,
{
    if i>=end {Seq::empty()} else {
        seq![((),if i>=k {1nat} else {0nat})]+pattern(i+1,end,k)
    }
}
pub open spec fn first_hit(path:t::History<(),nat>)->nat decreases path.len() {
    if path.len()==0 || path.first().1!=0 {0} else {1+first_hit(path.drop_first())}
}
proof fn feasible_pattern(i:nat,end:nat,k:nat)
    requires i<=end,k<=end,
    ensures ({
        let path=pattern(i,end,k);let steps=schedule(i,end,k);
        &&& physical(path,steps,if i>k {3} else {2},if i>k {1} else {0})
        &&& first_hit(path)==(if k<i {0} else {k-i})
        &&& path.len()==end-i
    }), decreases end-i,
{
    if i<end {
        feasible_pattern(i+1,end,k);
        let path=pattern(i,end,k);let steps=schedule(i,end,k);
        assert(path.drop_first() =~= pattern(i+1,end,k));
        assert(steps.drop_first() =~= schedule(i+1,end,k));
        reveal_with_fuel(batch,3);
    }
}

// p[k] is the simulator's probability of label k for this fixed public
// setup. The full test observes every row through B. No time law is assumed.
pub proof fn minimax(budget:nat,p:Seq<real>)->(k:nat)
    requires p.len()==budget+1,crate::public_dispatcher::entry_mass(p)<=1real,
        forall|i:int| 0<=i<p.len() ==> 0real<=#[trigger] p[i],
    ensures k<=budget,
        physical(pattern(0,budget,k),schedule(0,budget,k),2,0),
        first_hit(pattern(0,budget,k))==k,
        ((budget+1) as real)*(1real-p[k as int])>=budget as real,
{
    let idx=crate::public_dispatcher::least_entry(p);
    let k=idx as nat;
    feasible_pattern(0,budget,k);
    assert(((budget+1) as real)*(1real-p[idx])==(p.len() as real)-(p.len() as real)*p[idx])
        by(nonlinear_arith) requires p.len()==budget+1;
    k
}

// Pair original tapes with lawful marginals, then toss one independent fair
// coin. Each triple contains the actual history and both possible ideal runs
// on that same paired tape. No independent per-round probabilities enter.
pub type Triple<V>=(V,V,V);
pub open spec fn votes<V>(c:Triple<V>,test:spec_fn(V)->bool)->nat {
    (if test(c.1) {1nat} else {0nat})+(if test(c.2) {1nat} else {0nat})
}
pub open spec fn cost<V>(c:Triple<V>)->nat {
    (if c.0==c.1 {0nat} else {1nat})+(if c.0==c.2 {0nat} else {1nat})
}
pub proof fn weighted_bound<V>(rows:Seq<(Triple<V>,nat)>,test:spec_fn(V)->bool)
    ensures ({
        let actual=weighted(rows,|c:Triple<V>| if test(c.0) {2nat} else {0nat});
        let ideal=weighted(rows,|c:Triple<V>| votes(c,test));
        let bad=weighted(rows,|c:Triple<V>| cost(c));
        actual<=ideal+bad && ideal<=actual+bad
    }),
    decreases rows.len(),
{
    if rows.len()>0 {
        let (c,w)=rows.first();
        let a=if test(c.0) {2nat} else {0nat};
        let b=votes(c,test);let k=cost(c);
        assert(a<=b+k && b<=a+k);
        assert(w*a<=w*b+w*k && w*b<=w*a+w*k) by(nonlinear_arith)
            requires a<=b+k,b<=a+k;
        weighted_bound(rows.drop_first(),test);
    }
}

}
