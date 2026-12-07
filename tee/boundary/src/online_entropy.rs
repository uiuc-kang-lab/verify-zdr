//! Product laws for public family parameters, independent adversary tapes and fresh per-call coins.
use vstd::prelude::*;
use crate::{binding_game as game,finite_oracle::{self as dist,Law},online_oracle::{self as engine,Adversary,Algorithms,Answer,Bytes,Keys,Limits,State}};
verus! {
pub struct Inputs {pub h384:Law<Bytes>,pub h256:Law<Bytes>,pub adversary:Law<Bytes>,pub leaf:Law<Bytes>,pub signing:Law<Bytes>}
pub open spec fn value(pair:bool,z:Inputs,f:Algorithms,b:Limits,program:spec_fn(Bytes)->Adversary,n:nat,
    observation:spec_fn(Keys,Bytes,Seq<Answer>,bool)->bool,h:Bytes,k:Bytes,a:Bytes)->nat {
    let keys=Keys{family384:h,family256:k};let actor=program(a);let m=engine::driver(f,keys,b,actor);
    let test=|s:State| if observation(keys,a,s.view,game::lost(s.calls,engine::curve(f,keys),engine::hash(f,keys))) {1nat}else{0nat};
    dist::run(pair,z.leaf,z.signing,m,n,test)(engine::initial())
}
pub open spec fn from_aux(pair:bool,z:Inputs,f:Algorithms,b:Limits,p:spec_fn(Bytes)->Adversary,n:nat,
    test:spec_fn(Keys,Bytes,Seq<Answer>,bool)->bool,h:Bytes,k:Bytes)->nat {
    dist::expectation(z.adversary,|a:Bytes| value(pair,z,f,b,p,n,test,h,k,a))
}
pub open spec fn from256(pair:bool,z:Inputs,f:Algorithms,b:Limits,p:spec_fn(Bytes)->Adversary,n:nat,
    test:spec_fn(Keys,Bytes,Seq<Answer>,bool)->bool,h:Bytes)->nat {
    dist::expectation(z.h256,|k:Bytes| from_aux(pair,z,f,b,p,n,test,h,k))
}
pub open spec fn experiment(pair:bool,z:Inputs,f:Algorithms,b:Limits,p:spec_fn(Bytes)->Adversary,n:nat,
    test:spec_fn(Keys,Bytes,Seq<Answer>,bool)->bool)->nat {
    dist::expectation(z.h384,|h:Bytes| from256(pair,z,f,b,p,n,test,h))
}
pub proof fn joint_marginal(z:Inputs,f:Algorithms,b:Limits,p:spec_fn(Bytes)->Adversary,n:nat,
    test:spec_fn(Keys,Bytes,Seq<Answer>,bool)->bool)
    ensures experiment(true,z,f,b,p,n,test)==experiment(false,z,f,b,p,n,test),
{
    let left=|h:Bytes| from256(true,z,f,b,p,n,test,h);let right=|h:Bytes| from256(false,z,f,b,p,n,test,h);
    assert forall|h:Bytes| #[trigger] left(h)==right(h) by {
        let l=|k:Bytes| from_aux(true,z,f,b,p,n,test,h,k);let r=|k:Bytes| from_aux(false,z,f,b,p,n,test,h,k);
        assert forall|k:Bytes| #[trigger] l(k)==r(k) by {
            let u=|a:Bytes| value(true,z,f,b,p,n,test,h,k,a);let v=|a:Bytes| value(false,z,f,b,p,n,test,h,k,a);
            assert forall|a:Bytes| #[trigger] u(a)==v(a) by {
                let keys=Keys {family384:h,family256:k};
                let w=|s:State| if test(keys,a,s.view,game::lost(s.calls,engine::curve(f,keys),engine::hash(f,keys))) {1nat}else{0nat};
                dist::marginal(z.leaf,z.signing,engine::driver(f,keys,b,p(a)),n,w);
            }
            dist::agree(z.adversary,u,v);
        }
        dist::agree(z.h256,l,r);
    }
    dist::agree(z.h384,left,right);
}

pub open spec fn certain()->spec_fn(Keys,Bytes,Seq<Answer>,bool)->bool {|k:Keys,a:Bytes,v:Seq<Answer>,lost:bool| true}
pub open spec fn total(z:Inputs,n:nat)->nat {
    dist::weight(z.h384)*(dist::weight(z.h256)*(dist::weight(z.adversary)*dist::power(dist::weight(z.leaf)*dist::weight(z.signing),n)))
}
pub proof fn normalization(z:Inputs,f:Algorithms,b:Limits,p:spec_fn(Bytes)->Adversary,n:nat)
    ensures experiment(true,z,f,b,p,n,certain())==total(z,n),experiment(false,z,f,b,p,n,certain())==total(z,n),
{
    let v=dist::power(dist::weight(z.leaf)*dist::weight(z.signing),n);
    let outer=|h:Bytes| from256(true,z,f,b,p,n,certain(),h);
    assert forall|h:Bytes| #[trigger] outer(h)==dist::weight(z.h256)*(dist::weight(z.adversary)*v) by {
        let mid=|k:Bytes| from_aux(true,z,f,b,p,n,certain(),h,k);
        assert forall|k:Bytes| #[trigger] mid(k)==dist::weight(z.adversary)*v by {
            let inner=|a:Bytes| value(true,z,f,b,p,n,certain(),h,k,a);
            assert forall|a:Bytes| #[trigger] inner(a)==v by {
                let keys=Keys {family384:h,family256:k};let machine=engine::driver(f,keys,b,p(a));
                dist::normal(z.leaf,z.signing,machine,n);
                let test=|s:State| if certain()(keys,a,s.view,game::lost(s.calls,engine::curve(f,keys),engine::hash(f,keys))) {1nat}else{0nat};
                assert(test =~= dist::unit::<State>());
            }
            dist::constant(z.adversary,inner,v);
        }
        dist::constant(z.h256,mid,dist::weight(z.adversary)*v);
    }
    dist::constant(z.h384,outer,dist::weight(z.h256)*(dist::weight(z.adversary)*v));
    joint_marginal(z,f,b,p,n,certain());
}
}
