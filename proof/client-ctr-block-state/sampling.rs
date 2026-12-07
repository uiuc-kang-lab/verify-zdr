// Finite source measure conditional on uniform supported tickets at live steps.
use vstd::prelude::*;
use crate::history::Outcome;
use crate::law::{next,power};
use crate::support::{accepted,decode,digits,over,rank,source_ticket,total,value,constants};
verus! {
pub enum Event { Retain(nat,nat), Waiting, Exhausted }
pub open spec fn valid(e:Event) -> bool {
    match e {Event::Retain(l,h)=>l<=h<=accepted(),_=>true}
}
pub open spec fn interval(e:Event) -> (nat,nat) {
    match e {Event::Retain(l,h)=>(l,h),_=>(0,0)}
}
pub open spec fn hit(e:Event,o:Outcome) -> nat {
    match e {
        Event::Retain(l,h)=>if o is Scale && l<=rank(digits(o->Scale_1))<h {1} else {0},
        Event::Waiting=>if o is Waiting {1} else {0},
        Event::Exhausted=>if o is Unscaled {1} else {0},
    }
}
pub open spec fn mass(n:nat,k:nat,e:Event) -> nat decreases n,0nat,0nat {
    if n==0 {hit(e,Outcome::Waiting(k))} else {upto((n-1) as nat,k,e,total())}
}
pub open spec fn branch(n:nat,k:nat,e:Event,z:nat) -> nat decreases n,1nat,0nat {
    match next(k,0,value(decode(z))) {
        Outcome::Waiting(j)=>mass(n,j,e),
        out=>power(total(),n)*hit(e,out),
    }
}
pub open spec fn upto(n:nat,k:nat,e:Event,b:nat) -> nat decreases n,2nat,b {
    if b==0 {0} else {upto(n,k,e,(b-1) as nat)+branch(n,k,e,(b-1) as nat)}
}
#[verifier::nonlinear]
proof fn span(n:nat,k:nat,e:Event,a:nat,b:nat,c:nat)
    requires a<=b,forall|z:nat| a<=z<b ==> #[trigger] branch(n,k,e,z)==c,
    ensures upto(n,k,e,b)==upto(n,k,e,a)+(b-a)*c, decreases b
{
    if b>a {
        span(n,k,e,a,(b-1) as nat,c);
        assert(branch(n,k,e,(b-1) as nat)==c);
    }
}
#[verifier::nonlinear]
pub proof fn recurrence(n:nat,k:nat,e:Event)
    requires k<=99,valid(e),
    ensures mass(n+1,k,e)==if k==99 {power(total(),n+1)*hit(e,Outcome::Unscaled(0))}
        else {let (l,h)=interval(e); ((h-l) as nat)*power(total(),n)+over()*mass(n,k+1,e)}
{
    constants();
    let t=total();let a=accepted();let (l,h)=interval(e);
    if k==99 {
        let c=power(t,n)*hit(e,Outcome::Unscaled(0));
        assert forall|z:nat| z<t implies #[trigger] branch(n,k,e,z)==c by {source_ticket(z,k,0);}
        span(n,k,e,0,t,c);
    } else {
        assert forall|z:nat| z<l implies #[trigger] branch(n,k,e,z)==0 by {source_ticket(z,k,0);}
        assert forall|z:nat| l<=z<h implies #[trigger] branch(n,k,e,z)==power(t,n) by {source_ticket(z,k,0);}
        assert forall|z:nat| h<=z<a implies #[trigger] branch(n,k,e,z)==0 by {source_ticket(z,k,0);}
        assert forall|z:nat| a<=z<t implies #[trigger] branch(n,k,e,z)==mass(n,k+1,e) by {source_ticket(z,k,0);}
        span(n,k,e,0,l,0);span(n,k,e,l,h,power(t,n));span(n,k,e,h,a,0);span(n,k,e,a,t,mass(n,k+1,e));
    }
}
#[verifier::nonlinear]
pub proof fn equal_supported_mass(n:nat,k:nat,l:nat,h:nat)
    requires k<=99,l<=h<=accepted(),
    ensures mass(n,k,Event::Retain(l,h))==(h-l)*mass(n,k,Event::Retain(0,1)),
    decreases n
{
    if n>0 {
        let m=(n-1) as nat;constants();
        recurrence(m,k,Event::Retain(l,h));recurrence(m,k,Event::Retain(0,1));
        if k<99 {equal_supported_mass(m,k+1,l,h);}
    }
}
#[verifier::nonlinear]
pub proof fn stopped_mass(n:nat,k:nat)
    requires k<=99,
    ensures mass(n,k,Event::Waiting)==if k+n<100 {power(over(),n)} else {0},
        mass(n,k,Event::Exhausted)==if k+n<100 {0}
            else {power(over(),(99-k) as nat)*power(total(),(n+k-99) as nat)},
        mass(n,k,Event::Waiting)+mass(n,k,Event::Exhausted)+mass(n,k,Event::Retain(0,accepted()))==power(total(),n),
    decreases n
{
    if n>0 {
        let m=(n-1) as nat;constants();
        recurrence(m,k,Event::Waiting);recurrence(m,k,Event::Exhausted);recurrence(m,k,Event::Retain(0,accepted()));
        if k<99 {
            stopped_mass(m,k+1);constants();
            assert(power(over(),(99-k) as nat)==over()*power(over(),(98-k) as nat));
        }
    }
}
} // verus!
