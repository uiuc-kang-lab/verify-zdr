//! Restore the first ordinary sender-exit mask to a causal application simulator.
#[path = "joint_environment.rs"]
mod joint;
use joint as j;
use vstd::prelude::*;

verus! {

// O retains timing, the descriptor, all other public effects, and all later
// poll results. Only the first return with mask 1 or 17 uses Some(hangup).
pub type Public<O> = (O, Option<bool>);

// A coarse row uses Some(false) as a marker for the first eligible return.
// The outer marker refers to just that one event. The wrappers below
// enforce this by moving subsequent raw bits to the retained public part.
pub type Raw<O> = (O, Option<bool>);
pub type Tagged<O> = Public<Raw<O>>;
pub open spec fn tag<O>(raw: Raw<O>, used: bool) -> Tagged<O> {
    if used { (raw, None) } else { ((raw.0, None), raw.1) }
}

pub open spec fn marked<S,C,O,U,A>(w: j::World<S,C,Raw<O>,U,A>)
    -> j::World<(S,bool),C,Tagged<O>,U,A> {
    |s:(S,bool), u:U, a:A, c:C| {
        let (next,raw,delivery) = w(s.0,u,a,c);
        ((next,s.1 || raw.1.is_some()), tag(raw,s.1), delivery)
    }
}

// The marker and the retained part reconstruct the original public row.
// Conversely the marker can be generated online from the raw row and one
// bit of public state recording whether an eligible mask has occurred.
pub open spec fn raw_row<O>(p:Tagged<O>) -> Raw<O> {
    match p.1 {Some(b)=>(p.0.0,Some(b)), None=>p.0}
}
pub proof fn lossless_tag<O>(p:Raw<O>,used:bool)
    ensures raw_row(tag(p,used))==p,
{}

pub open spec fn color<O>(p:Public<O>, ticket:bool) -> Public<O> {
    (p.0, if p.1.is_some() { Some(ticket) } else { None })
}

pub open spec fn repaint<S,C,O,U,A>(w:j::World<S,C,Public<O>,U,A>, ticket:bool)
    -> j::World<S,C,Public<O>,U,A> {
    |s:S,u:U,a:A,c:C| {
        let (next,p,delivery) = w(s,u,a,c);
        (next,color(p,ticket),delivery)
    }
}

pub open spec fn first_mask<S,C,O,U,A>(w:j::World<S,C,Raw<O>,U,A>,
    env:j::Env<Tagged<O>,U>, host:j::Host<Tagged<O>,A>, state:(S,bool),
    h:j::History<Tagged<O>>, tape:Seq<C>) -> Option<bool> decreases tape.len()
{
    if tape.len()==0 || env(h).is_none() { None } else {
        let (next,row) = j::advance(marked(w),host,state,h,env(h).unwrap(),tape[0]);
        if row.public.1.is_some() { row.public.1 }
        else { first_mask(w,env,host,next,h.push(row),tape.skip(1)) }
    }
}

// Couple each guessed real execution to the original with the same full
// tape. Before the first marked return the adaptive strategy sees precisely
// the same history. After a correct guess all subsequent masks are retained.
pub proof fn correct_ticket<S,C,O,U,A>(w:j::World<S,C,Raw<O>,U,A>,
    env:j::Env<Tagged<O>,U>, host:j::Host<Tagged<O>,A>, state:(S,bool),
    h:j::History<Tagged<O>>, tape:Seq<C>, ticket:bool)
    requires state.1 || first_mask(w,env,host,state,h,tape).is_none()
                      || first_mask(w,env,host,state,h,tape)==Some(ticket),
    ensures j::run(marked(w),env,host,state,h,tape)
        == j::run(repaint(marked(w),ticket),env,host,state,h,tape),
    decreases tape.len(),
{
    if tape.len()>0 && env(h).is_some() {
        let cmd = env(h).unwrap();
        let (next,row) = j::advance(marked(w),host,state,h,cmd,tape[0]);
        let (other,painted) = j::advance(repaint(marked(w),ticket),host,state,h,cmd,tape[0]);
        assert(row==painted && next==other);
        correct_ticket(w,env,host,next,h.push(row),tape.skip(1),ticket);
    }
}

// A wrong ticket is detectable in the full history even if the host stops
// immediately or takes unrelated later actions. The difference cannot be
// erased by the eventual delivery of the same answer.
pub proof fn wrong_ticket<S,C,O,U,A>(w:j::World<S,C,Raw<O>,U,A>,
    env:j::Env<Tagged<O>,U>, host:j::Host<Tagged<O>,A>, state:(S,bool),
    h:j::History<Tagged<O>>, tape:Seq<C>, ticket:bool)
    requires first_mask(w,env,host,state,h,tape)==Some(!ticket),
    ensures j::run(marked(w),env,host,state,h,tape)
        != j::run(repaint(marked(w),ticket),env,host,state,h,tape),
    decreases tape.len(),
{
    let cmd=env(h).unwrap();
    let arm=marked(w);
    let guess=repaint(arm,ticket);
    let (next,r)=j::advance(arm,host,state,h,cmd,tape[0]);
    let (other,p)=j::advance(guess,host,state,h,cmd,tape[0]);
    if r.public.1.is_some() {
        j::retains(arm,env,host,next,h.push(r),tape.skip(1));
        j::retains(guess,env,host,other,h.push(p),tape.skip(1));
        let a=j::run(arm,env,host,state,h,tape);
        let b=j::run(guess,env,host,state,h,tape);
        let i=h.len() as int;
        assert(h.push(r)[i]==r && h.push(p)[i]==p);
        assert(a[i]==r && b[i]==p);
    } else {
        assert(r==p && next==other);
        wrong_ticket(w,env,host,next,h.push(r),tape.skip(1),ticket);
    }
}

pub open spec fn paint_history<O>(h:j::History<Public<O>>, t:bool) -> j::History<Public<O>> {
    h.map(|_:int,r:j::Round<Public<O>>| j::Round {
        signal:r.signal, public:color(r.public,t), private:r.private })
}
pub open spec fn paint_host<O>(h:j::HostHistory<Public<O>>,t:bool) -> j::HostHistory<Public<O>> {
    h.map(|_:int,r:(j::Bytes,Public<O>)| (r.0,color(r.1,t)))
}

// Each full adversary interacting with a fixed-color publisher is a legal
// adversary in the coarse game. The host wrapper only reads the public view.
pub proof fn run_repaint<S,C,O,U,A>(w:j::World<S,C,Public<O>,U,A>,
    env:j::Env<Public<O>,U>,host:j::Host<Public<O>,A>,state:S,
    h:j::History<Public<O>>,tape:Seq<C>,t:bool)
    ensures j::run(repaint(w,t),env,host,state,paint_history(h,t),tape)
        == paint_history(j::run(w,|k:j::History<Public<O>>|env(paint_history(k,t)),
             |k:j::HostHistory<Public<O>>,b:j::Bytes|host(paint_host(k,t),b),state,h,tape),t),
    decreases tape.len(),
{
    let eh = paint_history(h,t);
    assert(j::host_history(eh) =~= paint_host(j::host_history(h),t));
    if tape.len()>0 && env(eh).is_some() {
        let cmd=env(eh).unwrap();
        let (next,r)=j::advance(w,|k:j::HostHistory<Public<O>>,b:j::Bytes|host(paint_host(k,t),b),
            state,h,cmd,tape[0]);
        let painted=j::advance(repaint(w,t),host,state,eh,cmd,tape[0]).1;
        assert(eh.push(painted) =~= paint_history(h.push(r),t));
        run_repaint(w,env,host,next,h.push(r),tape.skip(1),t);
    }
}

pub proof fn coarse_then_ticket<S,C,O,U,A>(w:j::World<S,C,Public<O>,U,A>,ticket:bool)
    ensures repaint(repaint(w,false),ticket) == repaint(w,ticket)
{
    assert(repaint(repaint(w,false),ticket) =~= repaint(w,ticket));
}

#[verifier::reject_recursive_types(O)]
pub struct Trial<S,C,O,U,A> {
    pub env:j::Env<Tagged<O>,U>, pub host:j::Host<Tagged<O>,A>, pub state:S,
    pub tape:Seq<C>, pub test:j::Test<Tagged<O>>,
}
pub open spec fn score<S,C,O,U,A>(w:j::World<S,C,Raw<O>,U,A>,tr:Trial<S,C,O,U,A>,
                                  ticket:Option<bool>) -> int {
    let base=marked(w);
    let arm=match ticket { Some(t)=>repaint(base,t), None=>base };
    if (tr.test)(j::run(arm,tr.env,tr.host,(tr.state,false),Seq::empty(),tr.tape)) { 1 } else { 0 }
}

pub open spec fn reached<S,C,O,U,A>(w:j::World<S,C,Raw<O>,U,A>,tr:Trial<S,C,O,U,A>) -> bool {
    first_mask(w,tr.env,tr.host,(tr.state,false),Seq::empty(),tr.tape).is_some()
}

// Twice the pointwise acceptance difference for an independent fair ticket.
pub proof fn per_trial<S,C,O,U,A>(w:j::World<S,C,Raw<O>,U,A>,tr:Trial<S,C,O,U,A>)
    ensures ({
        let diff=2*score(w,tr,None)-score(w,tr,Some(false))-score(w,tr,Some(true));
        let cost:int=if reached(w,tr) {1} else {0};
        -cost<=diff<=cost
    })
{
    let mask=first_mask(w,tr.env,tr.host,(tr.state,false),Seq::empty(),tr.tape);
    match mask {
        Some(t) => {correct_ticket(w,tr.env,tr.host,(tr.state,false),Seq::empty(),tr.tape,t);}
        None => {
            correct_ticket(w,tr.env,tr.host,(tr.state,false),Seq::empty(),tr.tape,false);
            correct_ticket(w,tr.env,tr.host,(tr.state,false),Seq::empty(),tr.tape,true);
        }
    }
}

// Install the guess solely in the public half of the existing ideal machine.
// Its functionality, directive, releases, and addressed replies are identical.
pub proof fn online_publisher<F,M,K,T,O,U,A,D,L>(
    propose:j::Propose<M,A,T,D>, functionality:j::Functionality<F,U,A,D,K,L>,
    publish:j::Publish<M,A,D,L,T,Public<O>>, ticket:bool)
    ensures repaint(j::ideal(propose,functionality,publish),ticket) ==
        j::ideal(propose,functionality,
            |m:M,a:A,d:D,l:L,t:T| {
                let (n,p)=publish(m,a,d,l,t);
                (n,color(p,ticket))
            })
{
    assert(repaint(j::ideal(propose,functionality,publish),ticket) =~=
        j::ideal(propose,functionality,|m:M,a:A,d:D,l:L,t:T| {
            let (n,p)=publish(m,a,d,l,t);
            (n,color(p,ticket))
        }));
}

pub open spec fn total(n:nat, term:spec_fn(nat)->real) -> real decreases n {
    if n==0 {0real} else {total((n-1) as nat,term)+term((n-1) as nat)}
}
pub open spec fn acceptance<S,C,O,U,A>(w:j::World<S,C,Raw<O>,U,A>,
    tr:spec_fn(nat)->Trial<S,C,O,U,A>, mass:spec_fn(nat)->real,n:nat,t:Option<bool>) -> real {
    total(n,|i:nat|mass(i)*(score(w,tr(i),t) as real))
}
pub open spec fn reach_mass<S,C,O,U,A>(w:j::World<S,C,Raw<O>,U,A>,
    tr:spec_fn(nat)->Trial<S,C,O,U,A>, mass:spec_fn(nat)->real,n:nat) -> real {
    total(n,|i:nat|if reached(w,tr(i)) {mass(i)} else {0real})
}

pub proof fn mask_charge<S,C,O,U,A>(w:j::World<S,C,Raw<O>,U,A>,
    tr:spec_fn(nat)->Trial<S,C,O,U,A>, mass:spec_fn(nat)->real,n:nat)
    requires forall|i:nat|i<n ==> #[trigger] mass(i)>=0real,
    ensures ({
        let diff=2real*acceptance(w,tr,mass,n,None)-acceptance(w,tr,mass,n,Some(false))
                                              -acceptance(w,tr,mass,n,Some(true));
        let charge=reach_mass(w,tr,mass,n);
        -charge<=diff<=charge
    })
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        mask_charge(w,tr,mass,i);
        per_trial(w,tr(i));
        let x=score(w,tr(i),None) as real;
        let y=score(w,tr(i),Some(false)) as real;
        let z=score(w,tr(i),Some(true)) as real;
        let k=if reached(w,tr(i)) {1real} else {0real};
        assert(-k<=2real*x-y-z<=k);
        let m=mass(i);
        assert(-m*k<=2real*(m*x)-m*y-m*z<=m*k) by(nonlinear_arith)
            requires m>=0real, -k<=2real*x-y-z<=k;
    }
}

// ideal0 and ideal1 are the ideal acceptance probabilities for the two
// induced coarse tests in run_repaint. They may have different laws.
// A single coarse simulator must provide both guarantees for all strategies.
pub proof fn full_application_bound<S,C,O,U,A>(w:j::World<S,C,Raw<O>,U,A>,
    tr:spec_fn(nat)->Trial<S,C,O,U,A>,mass:spec_fn(nat)->real,n:nat,
    ideal0:real,ideal1:real,eps0:real,eps1:real)
    requires forall|i:nat|i<n ==> #[trigger] mass(i)>=0real,
        -eps0<=acceptance(w,tr,mass,n,Some(false))-ideal0<=eps0,
        -eps1<=acceptance(w,tr,mass,n,Some(true))-ideal1<=eps1,
    ensures ({
        let diff=acceptance(w,tr,mass,n,None)-(ideal0+ideal1)/2real;
        let bound=(reach_mass(w,tr,mass,n)+eps0+eps1)/2real;
        -bound<=diff<=bound
    })
{
    mask_charge(w,tr,mass,n);
}
}
