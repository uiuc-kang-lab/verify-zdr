use vstd::prelude::*;
use crate::{advantage, allocation::{self as alloc,Grid,Sheet},binding_game as game,
    finite_oracle::{self as law,Law},nitro_client::{Authority,Initiator},observer,resources,setup,
    watch::{self,Capture,History}};

verus! {

pub struct Candidate {pub history:History,pub capture:Option<Capture>}
pub struct Game {
    pub calls:Seq<game::Call>, pub slots:Seq<resources::LeafSlot>,
    pub verify:game::Verify, pub hash:game::Hash256,
}
impl Game {
    pub open spec fn loss(self)->bool {game::lost(self.calls,self.verify,self.hash)}
    pub open spec fn apply(self,x:Capture)->advantage::Execution {
        advantage::Execution{rows:x.rows,pair:x.pair,calls:self.calls,verify:self.verify,hash:self.hash}
    }
}
pub struct Caps {pub leaves:nat,pub issues:nat,pub uncovered:nat}
impl Caps {
    pub open spec fn threshold(self)->nat {self.leaves*self.issues+self.uncovered}
}

pub open spec fn trace_match<A:Authority,N:Initiator>(c:Candidate,g:Game)->bool {
    match c.capture {
        None=>false,
        Some(x)=> watch::observed::<A,N>(c.history,x) && x.log.len()<=g.calls.len()
            && g.calls.take(x.log.len() as int)==x.log,
    }
}
pub open spec fn capacity(g:Game,k:Caps)->bool {
    g.slots.len()<=k.leaves && resources::indexed(g.calls,g.slots,k.issues)
}
pub open spec fn hardware<N:Initiator>(c:Candidate,g:Game,k:Caps)->bool {
    let p=g.apply(c.capture.unwrap());
    advantage::spare(p).len()>k.uncovered || advantage::hash_miss::<N>(p)
}
pub open spec fn exception<A:Authority,N:Initiator>(c:Candidate,g:Game,k:Caps)->bool{
    !trace_match::<A,N>(c,g) || !capacity(g,k) || hardware::<N>(c,g,k)
}
proof fn matched_hit<A:Authority,N:Initiator>(c:Candidate,g:Game,k:Caps)
    requires watch::distinct(c.history)>k.threshold(), !exception::<A,N>(c,g,k),
    ensures g.loss(),
{
    let x=c.capture.unwrap();
    watch::extend::<A,N>(x,g.calls);
    if !g.loss(){
        resources::approval_capacity::<A,N>(g.apply(x),g.slots,k.leaves,k.issues,k.uncovered);
    }
}

pub open spec fn sheet<A:Authority,N:Initiator>(ideal:Law<Candidate>,games:Law<Game>,mass:Grid,k:Caps)->Sheet{
    Sheet{mass,bad:|i:int,j:int|exception::<A,N>(ideal[i].0,games[j].0,k),
        hit:|i:int|watch::distinct(ideal[i].0.history)>k.threshold(),loss:|j:int|games[j].0.loss(),
        ideal:|i:int|ideal[i].1,game:|j:int|games[j].1}
}
pub open spec fn fits<A:Authority,N:Initiator>(ideal:Law<Candidate>,games:Law<Game>,mass:Grid,k:Caps)->bool {
    let s=sheet::<A,N>(ideal,games,mass,k);
    &&& forall|i:int|0<=i<ideal.len() ==> #[trigger] s.row(games.len(),i)<=ideal[i].1*law::weight(games)
    &&& forall|j:int|0<=j<games.len() ==> #[trigger] s.column(ideal.len(),j)<=games[j].1*law::weight(ideal)
}
pub open spec fn unpaid<A:Authority,N:Initiator>(ideal:Law<Candidate>,games:Law<Game>,mass:Grid,k:Caps)->nat{
    let s=sheet::<A,N>(ideal,games,mass,k);
    alloc::sum(ideal.len(),|i:int|s.residual(games.len(),law::weight(games),i))
}

proof fn ordinary_expectation<X>(xs:Law<X>,f:spec_fn(X)->nat)
    ensures law::expectation(xs,f)==alloc::sum(xs.len(),|i:int|xs[i].1*f(xs[i].0)),
    decreases xs.len(),
{
    if xs.len()>0{
        let prev=xs.drop_last();
        ordinary_expectation(prev,f);
        assert forall|i:int|0<=i<prev.len() implies prev[i].1*f(prev[i].0)==xs[i].1*f(xs[i].0)
            by {assert(prev[i]==xs[i]);}
        alloc::same(prev.len(),|i:int|prev[i].1*f(prev[i].0),|i:int|xs[i].1*f(xs[i].0));
    }
}
proof fn expected_line<X>(xs:Law<X>,f:spec_fn(X)->nat,line:alloc::Line)
    requires forall|i:int|0<=i<xs.len() ==> (#[trigger] line(i))==xs[i].1*f(xs[i].0),
    ensures law::expectation(xs,f)==alloc::sum(xs.len(),line),
{
    ordinary_expectation(xs,f);
    alloc::same(xs.len(),|i:int|xs[i].1*f(xs[i].0),line);
}
pub open spec fn ideal_hit(c:Candidate,k:Caps)->nat {if watch::distinct(c.history)>k.threshold(){1}else{0}}
pub open spec fn loss_bit(g:Game)->nat {if g.loss(){1}else{0}}

pub open spec fn game_loss(games:Law<Game>)->nat {law::expectation(games,|g:Game|loss_bit(g))}
pub open spec fn ideal_hits(ideal:Law<Candidate>,k:Caps)->nat {law::expectation(ideal,|c:Candidate|ideal_hit(c,k))}

pub proof fn ideal_charge<A:Authority,N:Initiator>(ideal:Law<Candidate>,games:Law<Game>,mass:Grid,k:Caps)
    requires fits::<A,N>(ideal,games,mass,k),
    ensures ideal_hits(ideal,k)*law::weight(games)
        <=unpaid::<A,N>(ideal,games,mass,k)+game_loss(games)*law::weight(ideal),
{
    let s=sheet::<A,N>(ideal,games,mass,k);
    assert forall|i:int,j:int| 0<=i<ideal.len() && 0<=j<games.len() && #[trigger]s.amount(i,j)>0
        && (s.hit)(i) && !(s.bad)(i,j) implies (s.loss)(j) by {matched_hit::<A,N>(ideal[i].0,games[j].0,k);}
    alloc::charge_once(s,ideal.len(),games.len(),law::weight(ideal),law::weight(games));
    let h=|i:int|if (s.hit)(i){(s.ideal)(i)}else{0nat};
    let l=|j:int|if (s.loss)(j){(s.game)(j)}else{0nat};
    assert forall|i:int|0<=i<ideal.len() implies (#[trigger] h(i))==ideal[i].1*ideal_hit(ideal[i].0,k) by {
        let w=ideal[i].1;let b=ideal_hit(ideal[i].0,k);
        if (s.hit)(i) {assert(b==1);assert(w*b==w) by(nonlinear_arith) requires b==1;}
        else {assert(b==0);assert(w*b==0) by(nonlinear_arith) requires b==0;}
    }
    assert forall|j:int|0<=j<games.len() implies (#[trigger] l(j))==games[j].1*loss_bit(games[j].0) by {
        let w=games[j].1;let b=loss_bit(games[j].0);
        if (s.loss)(j) {assert(b==1);assert(w*b==w) by(nonlinear_arith) requires b==1;}
        else {assert(b==0);assert(w*b==0) by(nonlinear_arith) requires b==0;}
    }
    expected_line(ideal,|c:Candidate|ideal_hit(c,k),h);
    expected_line(games,|g:Game|loss_bit(g),l);
    assert(alloc::sum(ideal.len(),h)*law::weight(games)<=unpaid::<A,N>(ideal,games,mass,k)
        +alloc::sum(games.len(),l)*law::weight(ideal));
}

proof fn count_bound(h:History)
    ensures watch::distinct(h)<=h.len(),decreases h.len(),
{
    if h.len()>0{
        count_bound(h.drop_last());
        let old=observer::keys(h.drop_last(),|t:setup::Trial|observer::approved(t));
        if h.last().approval is Some {
            assert(watch::distinct(h)==old.insert(h.last().nonce).len());
        }
    }
}
pub open spec fn approved_calls(h:History)->nat decreases h.len() {
    if h.len()==0 {0} else {approved_calls(h.drop_last()) + if h.last().approval is Some {1nat}else{0nat}}
}
pub open spec fn repeat_calls(h:History)->nat decreases h.len() {
    if h.len()==0 {0} else {
        let previous=observer::keys(h.drop_last(),|t:setup::Trial|observer::approved(t));
        repeat_calls(h.drop_last()) + if h.last().approval is Some && previous.contains(h.last().nonce){1nat}else{0nat}
    }
}
proof fn distinct_report(h:History)
    ensures approved_calls(h)==watch::distinct(h)+repeat_calls(h),decreases h.len(),
{
    if h.len()>0{
        distinct_report(h.drop_last());
        let old=observer::keys(h.drop_last(),|t:setup::Trial|observer::approved(t));
        if h.last().approval is Some {
            if old.contains(h.last().nonce) {assert(old.insert(h.last().nonce) =~= old);}
            assert(watch::distinct(h)==old.insert(h.last().nonce).len());
        }
    }
}
pub proof fn report_mass(source:Law<History>)
    ensures law::expectation(source,|h:History|approved_calls(h))
        ==law::expectation(source,|h:History|watch::distinct(h)) + law::expectation(source,|h:History|repeat_calls(h)),
    decreases source.len(),
{
    if source.len()>0{
        let prev=source.drop_last();let (h,w)=source.last();
        report_mass(prev);distinct_report(h);
        assert(w*approved_calls(h)==w*watch::distinct(h)+w*repeat_calls(h)) by(nonlinear_arith)
            requires approved_calls(h)==watch::distinct(h)+repeat_calls(h);
    }
}
pub open spec fn pass(h:History,t:nat)->nat{if watch::distinct(h)>t{1}else{0}}
pub proof fn mean_to_tail(source:Law<History>,cap:nat,t:nat)
    requires t<cap,forall|i:int|0<=i<source.len() && (#[trigger]source[i]).1>0 ==> source[i].0.len()<=cap,
    ensures law::expectation(source,|h:History|watch::distinct(h))
        <=t*law::weight(source)+((cap-t) as nat)*law::expectation(source,|h:History|pass(h,t)),
    decreases source.len(),
{
    if source.len()>0{
        let prev=source.drop_last();let (h,w)=source.last();
        assert forall|i:int|0<=i<prev.len() && (#[trigger]prev[i]).1>0 implies prev[i].0.len()<=cap
            by {assert(prev[i]==source[i]);}
        mean_to_tail(prev,cap,t);
        let c=watch::distinct(h);let b=pass(h,t);let span=(cap-t) as nat;
        count_bound(h);
        assert(w*c<=w*(t+span*b)) by(nonlinear_arith)
            requires w==0 || (b==0 && c<=t) || (b==1 && c<=t+span);
        let f=|h:History|watch::distinct(h);let v=|h:History|pass(h,t);
        assert(law::expectation(source,f)<=t*law::weight(source)+span*law::expectation(source,v)) by(nonlinear_arith)
            requires law::expectation(source,f)==law::expectation(prev,f)+w*c,
                law::expectation(source,v)==law::expectation(prev,v)+w*b,law::weight(source)==law::weight(prev)+w,
                law::expectation(prev,f)<=t*law::weight(prev)+span*law::expectation(prev,v),w*c<=w*(t+span*b);
    }
}

pub open spec fn distance(a:nat,b:nat,r:nat,i:nat)->nat{
    if a*i>=b*r{(a*i-b*r) as nat}else{(b*r-a*i) as nat}
}
proof fn multiply(a:nat,b:nat,c:nat) requires a<=b,ensures a*c<=b*c,
{vstd::arithmetic::mul::lemma_mul_inequality(a as int,b as int,c as int);}

proof fn normalize(f:nat,t:nat,w:nat,r:nat,i:nat,g:nat,a:nat,b:nat,u:nat,l:nat,n:nat,d:nat)
    requires f<=t*r+w*a,b*g<=u+l*i,l*d<=n*g,
    ensures f*i*g*d<=t*r*i*g*d+w*(distance(a,b,r,i)*g*d+r*u*d+r*i*n*g),
{
    let delta=distance(a,b,r,i);
    multiply(f,t*r+w*a,i*g*d);
    multiply(a*i,delta+b*r,w*g*d);
    multiply(b*g,u+l*i,w*r*d);
    multiply(l*d,n*g,w*r*i);
    // Normalize products as ring identities; the remaining comparison is linear.
    assert(f*i*g*d==f*(i*g*d)) by(nonlinear_arith);
    assert((t*r+w*a)*(i*g*d)==t*r*i*g*d+w*a*i*g*d) by(nonlinear_arith);
    assert((a*i)*(w*g*d)==w*a*i*g*d) by(nonlinear_arith);
    assert((delta+b*r)*(w*g*d)==w*delta*g*d+w*b*g*r*d) by(nonlinear_arith);
    assert((b*g)*(w*r*d)==w*b*g*r*d) by(nonlinear_arith);
    assert((u+l*i)*(w*r*d)==w*r*u*d+w*r*l*i*d) by(nonlinear_arith);
    assert((l*d)*(w*r*i)==w*r*l*i*d) by(nonlinear_arith);
    assert((n*g)*(w*r*i)==w*r*i*n*g) by(nonlinear_arith);
    assert(w*(delta*g*d+r*u*d+r*i*n*g)==w*delta*g*d+w*r*u*d+w*r*i*n*g) by(nonlinear_arith);
}

pub proof fn public_approval_floor<A:Authority,N:Initiator>(source:Law<History>,ideal:Law<Candidate>,games:Law<Game>,
    mass:Grid,k:Caps,attempts:nat,floor:nat,repeats:nat,num:nat,den:nat)
    requires law::weight(source)>0,law::weight(ideal)>0,law::weight(games)>0,den>0,
        k.threshold()<attempts<=usize::MAX,
        forall|i:int|0<=i<source.len() && (#[trigger]source[i]).1>0 ==> source[i].0.len()<=attempts,
        floor+repeats<=law::expectation(source,|h:History|approved_calls(h)),
        law::expectation(source,|h:History|repeat_calls(h))<=repeats,fits::<A,N>(ideal,games,mass,k),
        game_loss(games)*den<=law::weight(games)*num,
    ensures ({
        let r=law::weight(source); let i=law::weight(ideal); let g=law::weight(games);
        let t=k.threshold(); let width=(attempts-t) as nat;
        let a=law::expectation(source,|h:History|pass(h,t));let b=ideal_hits(ideal,k);
        let u=unpaid::<A,N>(ideal,games,mass,k);let delta=distance(a,b,r,i);
        &&& b*g<=u+game_loss(games)*i
        &&& floor*i*g*den<=t*r*i*g*den+width*(delta*g*den+r*u*den+r*i*num*g)
        &&& floor*i*g*den>t*r*i*g*den+width*(r*u*den+r*i*num*g) ==> delta>0
    }),
{
    let t=k.threshold();
    report_mass(source);mean_to_tail(source,attempts,t);
    ideal_charge::<A,N>(ideal,games,mass,k);
    let g=law::weight(games);let r=law::weight(source);let i=law::weight(ideal);
    assert(g*num==num*g) by(nonlinear_arith);
    normalize(floor,t,(attempts-t) as nat,law::weight(source),law::weight(ideal),law::weight(games),
        law::expectation(source,|h:History|pass(h,t)),ideal_hits(ideal,k),
        unpaid::<A,N>(ideal,games,mass,k),game_loss(games),num,den);
    let a=law::expectation(source,|h:History|pass(h,t));let b=ideal_hits(ideal,k);
    let delta=distance(a,b,r,i);
    if delta==0 {assert(delta*g*den==0) by(nonlinear_arith) requires delta==0;}
}

}
