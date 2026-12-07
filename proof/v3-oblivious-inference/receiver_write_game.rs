//! A joint public/recipient test for the gated dispatcher fixture.
#[path = "joint_environment.rs"]
mod joint;
#[path = "joined_sender_delivery.rs"]
mod delivery;
use joint as j;
use vstd::prelude::*;

verus! {

// The public predicate recognizes a socket send by the enrolled notification
// receiver using only this epoch's visible kernel metadata. The addressed
// predicate recognizes a qualifying private answer at the selected address.
// Instantiation must justify both predicates on the actual stopped view.
pub struct Bits { pub wrote:bool, pub answered:bool }
pub open spec fn witness<P>(h:j::History<P>,send:spec_fn(P)->bool,answer:spec_fn(j::PrivateReply)->bool)
    -> Bits {
    Bits {
        wrote:exists|i:int| 0<=i<h.len() && send(#[trigger] h[i].public),
        answered:exists|i:int,k:int| 0<=i<h.len() && 0<=k<h[i].private.len()
                                  && answer(#[trigger] h[i].private[k]),
    }
}
pub open spec fn answered_without_write(b:Bits)->bool { b.answered && !b.wrote }

// The source bridge applies to the joined cover reader. A record reaching
// the decoder already required the full send return in this prefix. Tracking
// a visible send requires no access to the bytes copied by that syscall.
pub proof fn joined_cover_witness<P>(h:j::History<P>,send:spec_fn(P)->bool,answer:spec_fn(j::PrivateReply)->bool,
    cuts:Seq<delivery::Cut>,frozen:Option<Seq<u8>>)
    requires witness(h,send,answer).answered ==> delivery::run(cuts,frozen).delivered.is_some(),
        cuts.contains(delivery::Cut::SendRecorded) ==> witness(h,send,answer).wrote,
    ensures !answered_without_write(witness(h,send,answer)),
{
    delivery::receipt_order(cuts,frozen);
}

pub type Law<P>=Seq<(j::History<P>,real)>;
pub open spec fn rate<P>(law:Law<P>,test:j::Test<P>)->real decreases law.len() {
    if law.len()==0 {0real} else {
        rate(law.drop_last(),test)+if test(law.last().0) {law.last().1} else {0real}
    }
}

// This is an actual single joint test, including at an input/strategy's
// original adaptive stop. There is no choice of a different test per tape.
pub proof fn joint_test<P>(g:Law<P>,c:Law<P>,send:spec_fn(P)->bool,answer:spec_fn(j::PrivateReply)->bool)
    requires forall|i:int|0<=i<g.len() ==> !witness(#[trigger] g[i].0,send,answer).wrote,
        forall|i:int|0<=i<c.len() ==> !answered_without_write(witness(#[trigger] c[i].0,send,answer)),
    ensures ({
        let test=|h:j::History<P>|answered_without_write(witness(h,send,answer));
        rate(g,test)-rate(c,test)==rate(g,|h:j::History<P>|witness(h,send,answer).answered)
    })
    decreases g.len()+c.len(),
{
    if g.len()>0 {
        assert forall|i:int|0<=i<g.drop_last().len() implies
            !witness(#[trigger] g.drop_last()[i].0,send,answer).wrote by {assert(g.drop_last()[i]==g[i]);}
        assert(!witness(g.last().0,send,answer).wrote);
        joint_test(g.drop_last(),c,send,answer);
    } else if c.len()>0 {
        assert forall|i:int|0<=i<c.drop_last().len() implies
            !answered_without_write(witness(#[trigger] c.drop_last()[i].0,send,answer)) by {
            assert(c.drop_last()[i]==c[i]);}
        assert(!answered_without_write(witness(c.last().0,send,answer)));
        joint_test(g,c.drop_last(),send,answer);
    }
}

// For the two-bit projection the genuine support is 00,01 and the cover
// support is 00,10,11 (order: send, answer). They share only cell 00.
// g is the genuine answer probability, c the cover send probability, and
// delivered the part of c on which the cover also answered. No independence.
pub type Test=spec_fn(bool,bool)->bool;
pub open spec fn term(yes:bool,p:real)->real { if yes {p} else {0real} }
pub open spec fn gap(g:real,c:real,delivered:real,test:Test)->real {
    term(test(false,false),c-g)+term(test(false,true),g)
        -term(test(true,false),c-delivered)-term(test(true,true),delivered)
}
pub proof fn exact_projection(g:real,c:real,delivered:real,test:Test)
    requires 0real<=g<=1real,0real<=delivered<=c<=1real,
    ensures ({
        let limit=if g>c {g} else {c};
        let best:Test=if g>c { |s:bool,a:bool|!s && a } else { |s:bool,_a:bool|!s };
        &&& -limit<=gap(g,c,delivered,test)<=limit
        &&& gap(g,c,delivered,best)==limit
    })
{}

// Robust lower bound if public attribution has exceptions, or another
// producer can deliver. Each rate is for the same stopped strategy on its
// own arm. A coarse attribution error is charged only on qualifying answers.
pub proof fn imperfect_observation(g_answer:real,g_both:real,c_without:real,
                                  max_g_both:real,max_c_without:real)
    requires g_both<=max_g_both,c_without<=max_c_without,
    ensures g_answer-g_both-c_without >= g_answer-max_g_both-max_c_without,
{}
}
