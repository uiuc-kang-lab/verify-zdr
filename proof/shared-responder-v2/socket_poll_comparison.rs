//! The observation belongs to the invocation that constructed the retained
//! private record. No callback trace is an input to the public packet builder.
use crate::{PrivateResult,selected_producer as selected};
use owned_application as source;
use confined_boundary::{client,composition::Handler,Completion};
use confined_inference::generation_verified::clear_polls;
use vstd::prelude::*;

verus! {
pub proof fn addressed_return<C:client::Primitives,F:FnMut()->bool,G:FnMut()->bool>(
    left:&source::PrivateResult<source::selected_producer::Selected<'_,C,F>>,
    right:&PrivateResult<selected::Selected<'_,C,G>>,
)
    requires left.valid::<C>(),right.valid::<C>(),
        left.order().home()==right.order().home(),left.order().request()==right.order().request(),
        left.order().ep().response==right.order().ep().response,
        left.response().produced().before().shape()==right.response().produced().before().shape(),
        clear_polls(left.response().produced().decisions())==clear_polls(right.response().produced().decisions()),
    ensures ({
        let l=left.response().produced();let r=right.response().produced();
        let same=(left.order().home(),l.bytes())==(right.order().home(),r.bytes());
        &&& same || (l.before().bytes()!=r.before().bytes() && C::digest(l.before().bytes())==C::digest(r.before().bytes()))
        &&& !clear_polls(l.decisions()) ==> same && l.completion()==Completion::Cancelled && r.completion()==Completion::Cancelled
            && l.bytes()[9]==2 && l.bytes().len()==10
        &&& l.before().bytes()==r.before().bytes() ==> l.completion()==r.completion() && same
    }),
{
    source::selected_producer::delivered::<C,F>(left);
    selected::delivered::<C,G>(right);
    let l=left.response().produced();let r=right.response().produced();
    assert(l.valid(left.order().request(),left.order().ep().response));
    assert(r.valid(right.order().request(),right.order().ep().response));
    let q=left.order().request().skip(9);
    assert(l.before().measured(q,l.output(),l.completion(),l.decisions()));
    assert(r.before().measured(q,r.output(),r.completion(),r.decisions()));
    if !clear_polls(l.decisions()) || l.before().bytes()==r.before().bytes() {
        assert(confined_producer::actual_status(l.completion())==confined_producer::actual_status(r.completion()));
        match (l.completion(),r.completion()) {
            (Completion::Complete(_),Completion::Complete(_))=>{},
            _=>{},
        }
        assert(l.completion()==r.completion());
        match l.completion() {
            Completion::Complete(_)=>{},_=>{},
        }
        assert(l.bytes()[9]==r.bytes()[9]);
        if l.before().bytes()==r.before().bytes() {
            crate::socket_comparison::private_return::<C,F,G>(left,right);
        }
        if !clear_polls(l.decisions()) {
            assert(l.completion()==Completion::Cancelled);
            assert(l.bytes().len()==10 && r.bytes().len()==10);
            let id=left.order().request().subrange(1,9);
            assert forall|i:int| 0<=i<10 implies #[trigger] l.bytes()[i]==r.bytes()[i] by {
                if 0<i<9 {
                    assert(l.bytes()[i]==id[i-1]);
                    assert(r.bytes()[i]==id[i-1]);
                }
            }
            assert(l.bytes() =~= r.bytes());
        }
    }
}

/// When each invocation follows the same causal rule on its own earlier polls,
/// the natural stopping budget forces agreement through the last returned poll.
pub proof fn adaptive_return<C:client::Primitives,F:FnMut()->bool,G:FnMut()->bool>(
    left:&source::PrivateResult<source::selected_producer::Selected<'_,C,F>>,
    right:&PrivateResult<selected::Selected<'_,C,G>>,rule:confined_producer::Policy,
)
    requires left.valid::<C>(),right.valid::<C>(),
        left.order().home()==right.order().home(),left.order().request()==right.order().request(),
        left.order().ep().response==right.order().ep().response,
        left.response().produced().before().shape()==right.response().produced().before().shape(),
        confined_producer::follows_policy(rule,left.response().produced().decisions()),
        confined_producer::follows_policy(rule,right.response().produced().decisions()),
    ensures ({
        let l=left.response().produced();let r=right.response().produced();
        &&& (l.before().bytes()!=r.before().bytes() && C::digest(l.before().bytes())==C::digest(r.before().bytes()))
            || (l.decisions()==r.decisions() && l.completion()==r.completion()
                && (left.order().home(),l.bytes())==(right.order().home(),r.bytes()))
    }),
{
    source::selected_producer::delivered::<C,F>(left);
    selected::delivered::<C,G>(right);
    let l=left.response().produced();let r=right.response().produced();
    if l.before().bytes()==r.before().bytes() {
        assert(l.valid(left.order().request(),left.order().ep().response));
        assert(r.valid(right.order().request(),right.order().ep().response));
        let q=left.order().request().skip(9);
        assert(l.before().measured(q,l.output(),l.completion(),l.decisions()));
        assert(r.before().measured(q,r.output(),r.completion(),r.decisions()));
        let n=confined_producer::baseline(confined_inference::decoder::bf16_weights(l.before().bytes()),
            l.before().shape(),q,l.output().len()).1;
        confined_producer::adaptive(n,rule,l.decisions(),r.decisions());
        addressed_return::<C,F,G>(left,right);
    }
}

}
