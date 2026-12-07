use vstd::prelude::*;
use confined_boundary::{composition::Handler,nitro_client::Initiator,noise_nk::Primitives};
use crate::{bank_view::{Bank,Common},capture::{self,Book},dispatch,joint as j,portable,tape};
verus! {
pub open spec fn endpoint<V,P:Primitives,N:Initiator,H:Handler>(z:Seq<V>,b:Book<P,N,H>)->Bank<V,P,N,H>{
    Bank{prefix:z,board:b.initial(),tape:tape::events(b.moves())}
}
pub open spec fn observation<V,P:Primitives,N:Initiator,H:Handler,I:confined_boundary::effects::Io,
    S:confined_boundary::stream::Raw,M:confined_boundary::header::Monitor,D:confined_boundary::effects::Hash>(
    z:Seq<V>,d:crate::driver::Driver<P,N,H,I,S,M,D>)->portable::Observation<V>{
    (z,if !d.ready_cut(){None}else{Some(portable::encode(d.ledger().history()))})
}
// A selected positive endpoint consists of its real public prefix and initial
// board plus the data from the actual returned operations; it takes no vote.
pub proof fn transported<V,P:Primitives,N:Initiator,H:Handler>(z:Seq<V>,b:Book<P,N,H>,f:portable::Family<V>)
    requires b.failure().is_none(),({
        let y=endpoint(z,b);let t=y.trial(portable::observer(f));
        tape::choices(t.env,t.host,b.initial(),Seq::empty(),b.moves())
    }),
    ensures ({
        let y=endpoint(z,b);let o=portable::observer(f);
        &&& y.history(o)==b.history()
        &&& y.vote(o)==if (f.2)(z,portable::encode(b.history())){1nat}else{0nat}
    }),
{
    let y=endpoint(z,b);let o=portable::observer(f);let t=y.trial(o);
    tape::replay(t.env,t.host,b.initial(),Seq::empty(),b.moves(),Seq::empty());
    assert(Seq::empty()+b.history() =~= b.history());
    assert(tape::events(b.moves())+Seq::empty() =~= tape::events(b.moves()));
    portable::outer(y,f);
}
pub proof fn actual_cut<V,P:Primitives,N:Initiator,H:Handler,I:confined_boundary::effects::Io,
    S:confined_boundary::stream::Raw,M:confined_boundary::header::Monitor,D:confined_boundary::effects::Hash>(
    z:Seq<V>,d:crate::driver::Driver<P,N,H,I,S,M,D>,f:portable::Family<V>)
    requires d.valid(),d.ready_cut(),({
        let t=endpoint(z,d.ledger()).trial(portable::observer(f));
        tape::choices(t.env,t.host,d.ledger().initial(),Seq::empty(),d.ledger().moves())
    }),
    ensures ({
        let x=observation(z,d);let y=endpoint(z,d.ledger());let o=portable::observer(f);
        &&& x.0==z && x.1==Some(portable::encode(y.history(o)))
        &&& y.vote(o)==if (f.2)(z,x.1.unwrap()){1nat}else{0nat}
    }),
{
    d.covered();transported(z,d.ledger(),f);
}

}
