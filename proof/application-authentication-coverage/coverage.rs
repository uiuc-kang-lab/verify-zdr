// Partial transport between two finite laws with independently weighted atoms.
use vstd::prelude::*;
use crate::packet_events::{self as cv,Event,Query};
verus! {
pub type Digest=spec_fn(Seq<u8>)->Seq<u8>;
pub type Flow=spec_fn(int,int)->nat;
pub type Vector=spec_fn(int)->nat;

pub struct Release {pub events:Seq<Event>,pub wrong:bool,pub elsewhere:bool}
pub struct Native {pub weight:nat,pub selected:bool,pub censored:bool,pub calls:Seq<Release>}
pub struct Game {pub weight:nat,pub events:Seq<Event>}

pub open spec fn sum(n:nat,f:Vector)->nat decreases n {
    if n==0 {0}else{sum((n-1) as nat,f)+f(n as int-1)}
}
proof fn less(n:nat,f:Vector,g:Vector)
    requires forall|i:int|0<=i<n ==> #[trigger] f(i)<=g(i),
    ensures sum(n,f)<=sum(n,g),decreases n,
{if n>0 {less((n-1) as nat,f,g);assert(f(n as int-1)<=g(n as int-1));}}
proof fn equal(n:nat,f:Vector,g:Vector)
    requires forall|i:int|0<=i<n ==> #[trigger] f(i)==g(i),
    ensures sum(n,f)==sum(n,g),decreases n,
{if n>0 {equal((n-1) as nat,f,g);assert(f(n as int-1)==g(n as int-1));}}
proof fn add(n:nat,f:Vector,g:Vector)
    ensures sum(n,|i:int|f(i)+g(i))==sum(n,f)+sum(n,g),decreases n,
{if n>0 {add((n-1) as nat,f,g);}}
proof fn scale(n:nat,f:Vector,k:nat)
    ensures sum(n,|i:int|f(i)*k)==sum(n,f)*k,decreases n,
{
    let v=|i:int|f(i)*k;
    if n>0 {
        let p=(n-1) as nat;scale(p,f,k);
        assert(sum(n,v)==sum(p,v)+f(p as int)*k);
        assert(sum(n,f)==sum(p,f)+f(p as int));
        assert((sum(p,f)+f(p as int))*k==sum(p,f)*k+f(p as int)*k) by(nonlinear_arith);
    }else{assert(sum(n,v)==0 && sum(n,f)==0);}
}
proof fn zero(n:nat) ensures sum(n,|_:int|0nat)==0,decreases n,
{if n>0 {zero((n-1) as nat);}}

pub open spec fn row(m:nat,f:Flow,i:int)->nat {sum(m,|j:int|f(i,j))}
pub open spec fn col(n:nat,f:Flow,j:int)->nat {sum(n,|i:int|f(i,j))}
proof fn transpose(n:nat,m:nat,f:Flow)
    ensures sum(n,|i:int|row(m,f,i))==sum(m,|j:int|col(n,f,j)),decreases n,
{
    if n==0 {
        let a=|j:int|col(n,f,j);let z=|j:int|0nat;
        equal(m,a,z);zero(m);
    }else{
        let p=(n-1) as nat;transpose(p,m,f);
        let a=|j:int|col(p,f,j);let b=|j:int|f(p as int,j);let c=|j:int|col(n,f,j);
        equal(m,c,|j:int|a(j)+b(j));add(m,a,b);
    }
}

pub open spec fn wrong(n:Native)->bool {
    n.censored || exists|i:int|0<=i<n.calls.len() && (#[trigger] n.calls[i]).wrong
}
pub open spec fn local(n:Native)->bool {
    exists|i:int|0<=i<n.calls.len() && (#[trigger] n.calls[i]).wrong && n.calls[i].elsewhere
}
pub open spec fn fail(g:Game,q:Query,fd:Digest)->bool {!cv::counts(q,g.events,fd)}
pub open spec fn bad_game(g:Game,fd:Digest)->bool {fail(g,Query::InitiatorReceives,fd)||fail(g,Query::ResponderReceives,fd)}
pub open spec fn represented(n:Native,g:Game)->bool {
    &&& n.selected && !n.censored
    &&& forall|i:int|0<=i<n.calls.len() ==> (#[trigger] n.calls[i]).events==g.events
}
// The endpoint proof establishes this property of each selected resolved release.
pub open spec fn sound(r:Release,fd:Digest)->bool {
    !r.wrong || r.elsewhere || !cv::counts(Query::InitiatorReceives,r.events,fd)
        || !cv::counts(Query::ResponderReceives,r.events,fd)
}
pub open spec fn sound_native(n:Native,fd:Digest)->bool {
    forall|i:int|0<=i<n.calls.len() ==> sound(#[trigger] n.calls[i],fd)
}
proof fn edge(n:Native,g:Game,fd:Digest)
    requires sound_native(n,fd),represented(n,g),wrong(n),!local(n),
    ensures bad_game(g,fd),
{
    let i=choose|i:int|0<=i<n.calls.len() && (#[trigger] n.calls[i]).wrong;
    assert(sound(n.calls[i],fd));assert(n.calls[i].events==g.events);
}

pub open spec fn native_total(ns:Seq<Native>)->nat {sum(ns.len(),|i:int|ns[i].weight)}
pub open spec fn game_total(gs:Seq<Game>)->nat {sum(gs.len(),|j:int|gs[j].weight)}
pub open spec fn selected(n:Native)->nat {if n.selected {n.weight}else{0}}
pub open spec fn erroneous(n:Native)->nat {if n.selected && wrong(n) {n.weight}else{0}}
pub open spec fn admissible(ns:Seq<Native>,gs:Seq<Game>,f:Flow)->bool {
    &&& forall|i:int|0<=i<ns.len() ==> row(gs.len(),f,i)<= (#[trigger] ns[i]).weight*game_total(gs)
    &&& forall|j:int|0<=j<gs.len() ==> col(ns.len(),f,j)<= (#[trigger] gs[j]).weight*native_total(ns)
    &&& forall|i:int,j:int|0<=i<ns.len() && 0<=j<gs.len() && #[trigger] f(i,j)>0 ==> represented(ns[i],gs[j])
}
pub open spec fn unmatched(ns:Seq<Native>,gs:Seq<Game>,f:Flow,i:int)->nat {
    if ns[i].selected {(ns[i].weight*game_total(gs)-row(gs.len(),f,i)) as nat}else{0}
}
pub open spec fn other_charge(ns:Seq<Native>,gs:Seq<Game>,f:Flow,i:int)->nat {
    if ns[i].selected && local(ns[i]) {row(gs.len(),f,i)}else{0}
}
pub open spec fn charged(gs:Seq<Game>,f:Flow,fd:Digest)->Flow {
    |i:int,j:int| if bad_game(gs[j],fd) {f(i,j)}else{0}
}
pub open spec fn united(gs:Seq<Game>,fd:Digest)->nat {
    sum(gs.len(),|j:int| if bad_game(gs[j],fd) {gs[j].weight}else{0nat})
}
pub open spec fn intersection(gs:Seq<Game>,fd:Digest)->nat {
    sum(gs.len(),|j:int|if fail(gs[j],Query::InitiatorReceives,fd) && fail(gs[j],Query::ResponderReceives,fd) {gs[j].weight}else{0nat})
}
pub open spec fn game_cap(b:nat,ci:nat,cr:nat,overlap:nat)->nat {
    let x=(ci+cr-overlap) as nat;if x<b {x}else{b}
}
pub open spec fn failures(gs:Seq<Game>,q:Query,fd:Digest)->nat {
    sum(gs.len(),|j:int| if fail(gs[j],q,fd) {gs[j].weight}else{0nat})
}
pub open spec fn residual(ns:Seq<Native>,gs:Seq<Game>,f:Flow)->nat {
    sum(ns.len(),|i:int|unmatched(ns,gs,f,i))+sum(ns.len(),|i:int|other_charge(ns,gs,f,i))
}
// A censored selected row has no positive incident edge, including when its
// other retained calls happen to resemble a complete game execution.
pub proof fn censored_mass(ns:Seq<Native>,gs:Seq<Game>,f:Flow)
    requires admissible(ns,gs,f),
    ensures sum(ns.len(),|i:int|if ns[i].selected && ns[i].censored {ns[i].weight}else{0nat})*game_total(gs)
        <=sum(ns.len(),|i:int|unmatched(ns,gs,f,i)),
{
    let b=game_total(gs);let m=gs.len();
    let censored=|i:int|if ns[i].selected && ns[i].censored {ns[i].weight}else{0nat};
    let lost=|i:int|unmatched(ns,gs,f,i);
    assert forall|i:int|0<=i<ns.len() implies #[trigger] lost(i)>=censored(i)*b by {
        if ns[i].selected && ns[i].censored {
            assert forall|j:int|0<=j<m implies #[trigger] f(i,j)==0 by {
                if f(i,j)>0 {assert(represented(ns[i],gs[j]));}
            }
            equal(m,|j:int|f(i,j),|j:int|0nat);zero(m);
        }
    }
    less(ns.len(),|i:int|censored(i)*b,lost);scale(ns.len(),censored,b);
}
pub proof fn transport(ns:Seq<Native>,gs:Seq<Game>,f:Flow,fd:Digest)
    requires admissible(ns,gs,f),
        forall|i:int|0<=i<ns.len() && ns[i].selected && !ns[i].censored && ns[i].weight>0 ==> sound_native(#[trigger] ns[i],fd),
    ensures sum(ns.len(),|i:int|erroneous(ns[i]))*game_total(gs)
        <=residual(ns,gs,f)+united(gs,fd)*native_total(ns),
{
    let n=ns.len();let m=gs.len();let a=native_total(ns);let b=game_total(gs);
    let lost=|i:int|unmatched(ns,gs,f,i);let other=|i:int|other_charge(ns,gs,f,i);
    let c=charged(gs,f,fd);let on_rows=|i:int|row(m,c,i);
    let bad=|i:int|erroneous(ns[i]);let native=|i:int|bad(i)*b;
    let costs=|i:int|lost(i)+other(i)+on_rows(i);
    assert forall|i:int|0<=i<n implies #[trigger] native(i)<=costs(i) by {
        if bad(i)>0 && !local(ns[i]) {
            let original=|j:int|f(i,j);let priced=|j:int|c(i,j);
            assert forall|j:int|0<=j<m implies #[trigger] original(j)==priced(j) by {
                if f(i,j)>0 {assert(represented(ns[i],gs[j]));edge(ns[i],gs[j],fd);}
            }
            equal(m,original,priced);
        }
        assert(row(m,f,i)<=ns[i].weight*b);
    }
    less(n,native,costs);scale(n,bad,b);
    assert(native =~= (|i:int|bad(i)*b));
    assert(sum(n,native)==sum(n,bad)*b);
    add(n,lost,other);add(n,|i:int|lost(i)+other(i),on_rows);
    assert(costs =~= (|i:int| (|j:int|lost(j)+other(j))(i) + on_rows(i)));
    assert(sum(n,costs)==residual(ns,gs,f)+sum(n,on_rows));
    transpose(n,m,c);
    let on_cols=|j:int|col(n,c,j);let game_bad=|j:int|if bad_game(gs[j],fd) {gs[j].weight}else{0nat};
    assert forall|j:int|0<=j<m implies #[trigger] on_cols(j)<=game_bad(j)*a by {
        if bad_game(gs[j],fd) {
            equal(n,|i:int|c(i,j),|i:int|f(i,j));
            assert(col(n,f,j)<=gs[j].weight*a);
        }else{
            equal(n,|i:int|c(i,j),|i:int|0nat);zero(n);
        }
    }
    less(m,on_cols,|j:int|game_bad(j)*a);scale(m,game_bad,a);
    assert(game_bad =~= (|j:int|if bad_game(gs[j],fd) {gs[j].weight}else{0nat}));
    assert(sum(n,on_rows)==sum(m,on_cols));
    assert(sum(m,on_cols)<=united(gs,fd)*a);
}
pub proof fn game_masses(gs:Seq<Game>,fd:Digest)
    ensures united(gs,fd)+intersection(gs,fd)==failures(gs,Query::InitiatorReceives,fd)+failures(gs,Query::ResponderReceives,fd),
        united(gs,fd)<=game_total(gs),
        failures(gs,Query::InitiatorReceives,fd)<=game_total(gs),failures(gs,Query::ResponderReceives,fd)<=game_total(gs),
{
    let n=gs.len();let w=|j:int|gs[j].weight;
    let i=|j:int|if fail(gs[j],Query::InitiatorReceives,fd){w(j)}else{0nat};
    let r=|j:int|if fail(gs[j],Query::ResponderReceives,fd){w(j)}else{0nat};
    let u=|j:int|if bad_game(gs[j],fd){w(j)}else{0nat};
    let both=|j:int|if fail(gs[j],Query::InitiatorReceives,fd) && fail(gs[j],Query::ResponderReceives,fd) {w(j)}else{0nat};
    equal(n,|j:int|u(j)+both(j),|j:int|i(j)+r(j));add(n,u,both);add(n,i,r);
    less(n,u,w);less(n,i,w);less(n,r,w);
    assert(both =~= (|j:int|if fail(gs[j],Query::InitiatorReceives,fd) && fail(gs[j],Query::ResponderReceives,fd) {gs[j].weight}else{0nat}));
    assert(i =~= (|j:int|if fail(gs[j],Query::InitiatorReceives,fd){gs[j].weight}else{0nat}));
    assert(r =~= (|j:int|if fail(gs[j],Query::ResponderReceives,fd){gs[j].weight}else{0nat}));
    assert(u =~= (|j:int|if bad_game(gs[j],fd){gs[j].weight}else{0nat}));
}
pub open spec fn limited(v:nat,x:nat,b:nat)->nat {if x/b<v {x/b}else{v}}
pub proof fn finish(ns:Seq<Native>,gs:Seq<Game>,f:Flow,fd:Digest,ci:nat,cr:nat)
    requires game_total(gs)>0,admissible(ns,gs,f),
        forall|i:int|0<=i<ns.len() && ns[i].selected && !ns[i].censored && ns[i].weight>0 ==> sound_native(#[trigger] ns[i],fd),
        failures(gs,Query::InitiatorReceives,fd)<=ci,failures(gs,Query::ResponderReceives,fd)<=cr,
    ensures ({let v=sum(ns.len(),|i:int|selected(ns[i])); let bad=sum(ns.len(),|i:int|erroneous(ns[i]));
        bad<=limited(v,residual(ns,gs,f)+game_cap(game_total(gs),ci,cr,intersection(gs,fd))*native_total(ns),game_total(gs))<=v}),
{
    transport(ns,gs,f,fd);game_masses(gs,fd);
    let a=native_total(ns);let b=game_total(gs);let u=united(gs,fd);
    let bad=sum(ns.len(),|i:int|erroneous(ns[i]));
    less(ns.len(),|i:int|erroneous(ns[i]),|i:int|selected(ns[i]));
    let cap=game_cap(b,ci,cr,intersection(gs,fd));
    assert(u<=cap);
    assert(u*a<=cap*a) by(nonlinear_arith) requires u<=cap,a>=0;
    let x=residual(ns,gs,f)+cap*a;
    assert(bad*b<=x);
    assert(bad<=x/b) by {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x as int,b as int);
        if bad>x/b {
            assert(bad*b>=(x/b+1)*b) by(nonlinear_arith) requires bad>x/b,b>0;
            assert((x/b+1)*b==(x/b)*b+b) by(nonlinear_arith);
            assert(b*(x/b)==(x/b)*b) by(nonlinear_arith);
            assert(x%b<b);
        }
    }
}
}
