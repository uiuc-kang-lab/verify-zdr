//! Independently aggregate the stopped joint histories of two V3 worlds.
use crate::{adaptive_law as law, distance as d, joint as j};
use vstd::prelude::*;

verus! {

pub type Bins<V> = Seq<d::Bin<V>>;

pub open spec fn add<V>(bins:Bins<V>,view:V,l:nat,r:nat)->Bins<V>
    decreases bins.len(),
{
    if bins.len()==0 {seq![d::Bin{view,left:l,right:r}]} else {
        let b=bins.last();
        if b.view==view {
            bins.drop_last().push(d::Bin{view,left:b.left+l,right:b.right+r})
        } else {add(bins.drop_last(),view,l,r).push(b)}
    }
}

pub proof fn inserted<V>(bins:Bins<V>,view:V,l:nat,r:nat,test:d::Test<V>)
    requires d::distinct(bins),
    ensures ({
        let next=add(bins,view,l,r);
        &&& d::distinct(next)
        &&& d::left_total(next)==d::left_total(bins)+l
        &&& d::right_total(next)==d::right_total(bins)+r
        &&& d::left_yes(next,test)==d::left_yes(bins,test)+(if test(view) {l} else {0nat})
        &&& d::right_yes(next,test)==d::right_yes(bins,test)+(if test(view) {r} else {0nat})
        &&& forall|i:int| 0<=i<next.len() ==> (#[trigger] next[i]).view==view ||
            exists|k:int| 0<=k<bins.len() && (#[trigger] bins[k]).view==next[i].view
    }),
    decreases bins.len(),
{
    let next=add(bins,view,l,r);
    if bins.len()>0 {
        let p=bins.drop_last();
        let b=bins.last();
        assert(bins =~= p.push(b));
        assert(d::distinct(p));
        if b.view!=view {
            inserted(p,view,l,r,test);
            let q=add(p,view,l,r);
            assert forall|i:int| 0<=i<q.len() implies (#[trigger] q[i]).view!=b.view by {
                if q[i].view!=view {
                    let k=choose|k:int| 0<=k<p.len() && (#[trigger] p[k]).view==q[i].view;
                    assert(bins[k]==p[k] && bins[p.len() as int]==b);
                }
            }
        }
        assert forall|i:int| 0<=i<next.len() implies (#[trigger] next[i]).view==view ||
            exists|k:int| 0<=k<bins.len() && (#[trigger] bins[k]).view==next[i].view by {
            if i==next.len()-1 {
                assert(bins[p.len() as int]==b);
            } else if b.view==view {
                assert(next[i]==bins[i]);
            } else if next[i].view!=view {
                let q=add(p,view,l,r);
                assert(q[i]==next[i]);
                let k=choose|k:int| 0<=k<p.len() && (#[trigger] p[k]).view==q[i].view;
                assert(bins[k]==p[k]);
            }
        }
        let tail=if b.view==view {p} else {add(p,view,l,r)};
        assert(next.drop_last() =~= tail);
        assert(d::distinct(next));
    } else {
        assert(next.drop_last() =~= bins);
        assert(next[0].view==view);
    }
    assert(d::left_total(next)==d::left_total(bins)+l);
    assert(d::right_total(next)==d::right_total(bins)+r);
    assert(d::left_yes(next,test)==d::left_yes(bins,test)+(if test(view) {l} else {0nat}));
    assert(d::right_yes(next,test)==d::right_yes(bins,test)+(if test(view) {r} else {0nat}));
}

// Each arm can have its own state type, coin type, tape length and weights.
pub type Runs<S,C> = Seq<((S,Seq<C>),nat)>;
pub type Output<S,C,V> = spec_fn((S,Seq<C>))->V;

pub open spec fn collect<S,C,V>(rows:Runs<S,C>,out:Output<S,C,V>,base:Bins<V>,left:bool)->Bins<V>
    decreases rows.len(),
{
    if rows.len()==0 {base} else {
        let (run,mass)=rows.last();
        add(collect(rows.drop_last(),out,base,left),out(run),
            if left {mass} else {0},if left {0} else {mass})
    }
}

pub open spec fn total<S,C>(rows:Runs<S,C>)->nat {
    law::sum(rows,|r:((S,Seq<C>),nat)| r.1)
}
pub open spec fn accepted<S,C,V>(rows:Runs<S,C>,out:Output<S,C,V>,test:d::Test<V>)->nat {
    law::sum(rows,|r:((S,Seq<C>),nat)| if test(out(r.0)) {r.1} else {0})
}

pub proof fn counted<S,C,V>(rows:Runs<S,C>,out:Output<S,C,V>,base:Bins<V>,left:bool,test:d::Test<V>)
    requires d::distinct(base),
    ensures ({
        let bins=collect(rows,out,base,left);
        let yes=accepted(rows,out,test);
        &&& d::distinct(bins)
        &&& d::left_yes(bins,test)==d::left_yes(base,test)+(if left {yes} else {0nat})
        &&& d::right_yes(bins,test)==d::right_yes(base,test)+(if left {0nat} else {yes})
        &&& d::left_total(bins)==d::left_total(base)+(if left {total(rows)} else {0nat})
        &&& d::right_total(bins)==d::right_total(base)+(if left {0nat} else {total(rows)})
    }),
    decreases rows.len(),
{
    if rows.len()>0 {
        let p=rows.drop_last();
        let (run,mass)=rows.last();
        counted(p,out,base,left,test);
        inserted(collect(p,out,base,left),out(run),if left {mass} else {0},if left {0} else {mass},test);
    }
}

pub open spec fn history<S,C,P,U,A>(world:j::World<S,C,P,U,A>,env:j::Env<P,U>,
    host:j::Host<P,A>)->Output<S,C,j::History<P>> {
    |run:(S,Seq<C>)| j::run(world,env,host,run.0,Seq::empty(),run.1)
}

pub proof fn joint_distance<S,C,R,T,P,U,A>(a:j::World<S,C,P,U,A>,b:j::World<R,T,P,U,A>,
    left:Runs<S,C>,right:Runs<R,T>,env:j::Env<P,U>,host:j::Host<P,A>,test:d::Test<j::History<P>>)
    requires total(left)>0, total(right)>0,
    ensures ({
        let x=history(a,env,host);let y=history(b,env,host);
        let bins=collect(right,y,collect(left,x,Seq::empty(),true),false);
        let gap=|f:d::Test<j::History<P>>|
            d::arm_rate(law::sum(left,|r:((S,Seq<C>),nat)|
                if f(j::run(a,env,host,r.0.0,Seq::empty(),r.0.1)) {r.1} else {0}),total(left))
            -d::arm_rate(law::sum(right,|r:((R,Seq<T>),nat)|
                if f(j::run(b,env,host,r.0.0,Seq::empty(),r.0.1)) {r.1} else {0}),total(right));
        &&& -d::variation(bins)<=gap(test)<=d::variation(bins)<=1real
        &&& gap(d::best(bins))==d::variation(bins)
    }),
{
    let x=history(a,env,host);let y=history(b,env,host);
    assert forall|f:d::Test<j::History<P>>| #[trigger] accepted(left,x,f)==
        law::sum(left,|r:((S,Seq<C>),nat)| if f(j::run(a,env,host,r.0.0,Seq::empty(),r.0.1)) {r.1} else {0})
    by {
        assert((|r:((S,Seq<C>),nat)| if f(x(r.0)) {r.1} else {0nat}) =~=
            (|r:((S,Seq<C>),nat)| if f(j::run(a,env,host,r.0.0,Seq::empty(),r.0.1)) {r.1} else {0nat}));
    }
    assert forall|f:d::Test<j::History<P>>| #[trigger] accepted(right,y,f)==
        law::sum(right,|r:((R,Seq<T>),nat)| if f(j::run(b,env,host,r.0.0,Seq::empty(),r.0.1)) {r.1} else {0})
    by {
        assert((|r:((R,Seq<T>),nat)| if f(y(r.0)) {r.1} else {0nat}) =~=
            (|r:((R,Seq<T>),nat)| if f(j::run(b,env,host,r.0.0,Seq::empty(),r.0.1)) {r.1} else {0nat}));
    }
    let first=collect(left,x,Seq::empty(),true);
    let bins=collect(right,y,first,false);
    counted(left,x,Seq::empty(),true,test);
    counted(right,y,first,false,test);
    d::normalized_total_variation(bins);
    assert(-d::variation(bins)<=d::gap(bins,test)<=d::variation(bins));
    let best=d::best(bins);
    counted(left,x,Seq::empty(),true,best);
    counted(right,y,first,false,best);
}
}

verus! {
// Two admission schedules, each with its own complete eventual history.
// The arms may implement each schedule differently. Matching within each
// mode is enough, and the environment can stop or adapt within a mode.
pub open spec fn two<S,C>(first:(S,Seq<C>),second:(S,Seq<C>),mass:nat,n:nat)->Runs<S,C> {
    seq![(first,mass),(second,(n-mass) as nat)]
}

proof fn two_counts<S,C,V>(a:(S,Seq<C>),b:(S,Seq<C>),m:nat,n:nat,
    out:Output<S,C,V>,test:d::Test<V>)
    requires m<=n,
    ensures total(two(a,b,m,n))==n,
        accepted(two(a,b,m,n),out,test)==
            (if test(out(a)) {m} else {0nat})+(if test(out(b)) {(n-m) as nat} else {0nat}),
{
    let rows=two(a,b,m,n);
    assert(rows.drop_last() =~= seq![(a,m)]);
    assert(rows.drop_last().drop_last() =~= Seq::empty());
    reveal_with_fuel(law::sum,3);
}

pub proof fn two_modes<S,C,R,T,P,U,A>(a:j::World<S,C,P,U,A>,b:j::World<R,T,P,U,A>,
    env:j::Env<P,U>,host:j::Host<P,A>,a0:(S,Seq<C>),a1:(S,Seq<C>),b0:(R,Seq<T>),b1:(R,Seq<T>),
    l:nat,r:nat,n:nat,test:d::Test<j::History<P>>)
    requires 0<n, l<=n, r<=n,
        history(a,env,host)(a0)==history(b,env,host)(b0),
        history(a,env,host)(a1)==history(b,env,host)(b1),
    ensures ({
        let x=history(a,env,host);let y=history(b,env,host);
        let left=two(a0,a1,l,n);let right=two(b0,b1,r,n);
        let delta=l as int-r as int;
        let gap=|f:d::Test<j::History<P>>| accepted(left,x,f) as int-accepted(right,y,f) as int;
        let first=|h:j::History<P>| h==x(a0);
        &&& total(left)==n && total(right)==n
        &&& gap(test)==if test(x(a0))==test(x(a1)) {0} else if test(x(a0)) {delta} else {-delta}
        &&& gap(first)==if x(a0)==x(a1) {0} else {delta}
    }),
{
    let x=history(a,env,host);let y=history(b,env,host);
    let first=|h:j::History<P>| h==x(a0);
    two_counts(a0,a1,l,n,x,test);
    two_counts(b0,b1,r,n,y,test);
    two_counts(a0,a1,l,n,x,first);
    two_counts(b0,b1,r,n,y,first);
}
}

verus! {
proof fn accepted_bounds<V>(bins:Bins<V>,test:d::Test<V>)
    ensures d::left_yes(bins,test)<=d::left_total(bins),
        d::right_yes(bins,test)<=d::right_total(bins),
    decreases bins.len(),
{
    if bins.len()>0 {accepted_bounds(bins.drop_last(),test);}
}

pub open spec fn qualified<V>(bins:Bins<V>)->bool {
    d::distinct(bins) && d::left_total(bins)>0 && d::right_total(bins)>0
}
pub open spec fn rate<V>(bins:Bins<V>,test:d::Test<V>,left:bool)->real {
    if left {d::arm_rate(d::left_yes(bins,test),d::left_total(bins))}
    else {d::arm_rate(d::right_yes(bins,test),d::right_total(bins))}
}

proof fn conditional_bounds<V>(bins:Bins<V>,test:d::Test<V>)
    requires qualified(bins),
    ensures 0real<=rate(bins,test,true)<=1real, 0real<=rate(bins,test,false)<=1real,
        -d::variation(bins)<=rate(bins,test,true)-rate(bins,test,false)<=d::variation(bins),
{
    accepted_bounds(bins,test);
    d::normalized_total_variation(bins);
    assert(-d::variation(bins)<=d::gap(bins,test)<=d::variation(bins));
    assert forall|a:nat,b:nat| 0<b && a<=b implies 0real<=#[trigger] d::arm_rate(a,b)<=1real by {
        assert(0real<=a as real / (b as real)<=1real) by(nonlinear_arith)
            requires 0real<b as real, 0real<=a as real<=b as real;
    }
}

proof fn scaled_bound(k:real,x:real,limit:real)
    requires k>=0real, -limit<=x<=limit,
    ensures -(k*limit)<=k*x<=k*limit,
{
    assert(-(k*limit)<=k*x<=k*limit) by(nonlinear_arith)
        requires k>=0real, -limit<=x<=limit;
}

proof fn distribute(a:real,b:real,c:real)
    ensures (a-b)*c==a*c-b*c, c*(a-b)==c*a-c*b,
{
    assert((a-b)*c==a*c-b*c && c*(a-b)==c*a-c*b) by(nonlinear_arith);
}

proof fn heavier_first(p:real,q:real,a:real,b:real,c:real,e:real,f:real,s:real)
    requires 0real<=q<=p<=1real,-f<=a-b<=f,-s<=c-e<=s,0real<=a<=1real,0real<=e<=1real,
    ensures ({
        let gap=p*a+(1real-p)*c-q*b-(1real-q)*e;
        let budget=p-q+q*f+(1real-p)*s;
        -budget<=gap<=budget
    }),
{
    scaled_bound(q,a-b,f);
    scaled_bound(1real-p,c-e,s);
    scaled_bound(p-q,a-e,1real);
    distribute(a,b,q);
    distribute(c,e,1real-p);
    distribute(a,e,p-q);
    distribute(p,q,a);
    distribute(p,q,e);
    distribute(1real,p,e);
    distribute(1real,q,e);
}

// Arbitrary conditional laws within either release ordering. Their overlap
// is credited only to the extent that both arms select the ordering.
pub proof fn mixture_bound<V>(first:Bins<V>,second:Bins<V>,p:real,q:real,test:d::Test<V>)
    requires qualified(first),qualified(second),0real<=p<=1real,0real<=q<=1real,
    ensures ({
        let left=p*rate(first,test,true)+(1real-p)*rate(second,test,true);
        let right=q*rate(first,test,false)+(1real-q)*rate(second,test,false);
        let budget=if p>=q {p-q+q*d::variation(first)+(1real-p)*d::variation(second)}
            else {q-p+p*d::variation(first)+(1real-q)*d::variation(second)};
        -budget<=left-right<=budget
    }),
{
    conditional_bounds(first,test);
    conditional_bounds(second,test);
    let a=rate(first,test,true);let b=rate(first,test,false);
    let c=rate(second,test,true);let e=rate(second,test,false);
    let f=d::variation(first);let s=d::variation(second);
    if p>=q {
        heavier_first(p,q,a,b,c,e,f,s);
    } else {
        heavier_first(q,p,b,a,e,c,f,s);
    }
}
}

use crate::{addressed::{self,Address},experiment,retained_pipe as pipe,write_skew};

verus! {
pub open spec fn votes(first:bool,second:bool,mass:nat,total:nat)->int {
    (if first {mass as int} else {0})+(if second {total as int-mass as int} else {0})
}

proof fn observed_modes<V>(a:V,b:V,detected:bool,l:nat,r:nat,n:nat,test:d::Test<V>)
    requires detected==(a!=b),
    ensures ({
        let delta=l as int-r as int;
        let limit=if !detected {0} else if l>=r {delta} else {-delta};
        let diff=|f:d::Test<V>| votes(f(a),f(b),l,n)-votes(f(a),f(b),r,n);
        &&& -limit<=diff(test)<=limit
        &&& diff(|v:V| v==a)==if detected {delta} else {0}
    }),
{}

// Vary the conditional probability of the early atomic write while
// keeping the actual receipt record, interval backend and tape fixed.
pub proof fn admission_skew<S,A,C,P>(owner:Address,cap:nat,net:write_skew::Public<S,A,C,P>,
    env:j::Env<P,pipe::Request>,host:j::Host<P,A>,state:S,q:experiment::State<()>,buf:Seq<u8>,
    tape:Seq<C>,handed:bool,l:nat,r:nat,n:nat,test:d::Test<j::History<P>>)
    requires n>0, l<=n, r<=n, q.0.awaiting_receipt.contains_key(addressed::key(owner)),
    ensures ({
        let record=q.0.awaiting_receipt[addressed::key(owner)].record;
        let early=(state,(addressed::poll(q,owner,true).0,write_skew::view(buf+record)));
        let late=(state,pipe::waiting(owner,q,buf,handed));
        let world=pipe::world(owner,cap,write_skew::paused(net));
        let x=history(world,env,host);
        let detectable=record.len()>0 && write_skew::public_demand(owner,cap,net,env,host,late,Seq::empty(),tape)>buf.len();
        let delta=l as int-r as int;
        let bound=if !detectable {0} else if l>=r {delta} else {-delta};
        let gap=|f:d::Test<j::History<P>>|
            votes(f(x((early,tape))),f(x((late,tape))),l,n)-
            votes(f(x((early,tape))),f(x((late,tape))),r,n);
        let selects_early=|h:j::History<P>| h==x((early,tape));
        &&& -bound<=gap(test)<=bound
        &&& gap(selects_early)==if detectable {delta} else {0}
    }),
{
    hide(pipe::world);
    hide(write_skew::public_demand);
    hide(j::run);
    let record=q.0.awaiting_receipt[addressed::key(owner)].record;
    let early=(state,(addressed::poll(q,owner,true).0,write_skew::view(buf+record)));
    let late=(state,pipe::waiting(owner,q,buf,handed));
    let world=pipe::world(owner,cap,write_skew::paused(net));
    write_skew::joint_interval(owner,cap,net,env,host,state,q,buf,Seq::empty(),tape,handed);
    let x=history(world,env,host);
    let detectable=record.len()>0 && write_skew::public_demand(owner,cap,net,env,host,late,Seq::empty(),tape)>buf.len();
    assert((x((early,tape))!=x((late,tape)))==detectable);
    observed_modes(x((early,tape)),x((late,tape)),detectable,l,r,n,test);
}
}
