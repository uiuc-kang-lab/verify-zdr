//! Pull the adaptive read tester back onto both stock operands of the traffic game.
use vstd::prelude::*;
use crate::{blocks,padded as p,read,traffic as t};
verus! {
pub open spec fn public_view<T>(rules:spec_fn(T)->read::Rule,budget:spec_fn(T)->nat,
    vote:spec_fn(T,Option<Seq<u8>>)->bool)->spec_fn(T,Option<Seq<u8>>)->bool {
    |prior:T,frame:Option<Seq<u8>>|vote(prior,match frame {
        None=>None,Some(f)=>{
            let bound=if budget(prior)<=f.len(){budget(prior)}else{f.len()};
            Some(f.take(read::cut(rules(prior),f,bound) as int))
        },
    })
}
pub proof fn actual<T>(prior:T,rules:spec_fn(T)->read::Rule,budget:spec_fn(T)->nat,
    vote:spec_fn(T,Option<Seq<u8>>)->bool,reply:t::Reply)
    ensures p::frame_observer(public_view(rules,budget,vote))(prior,Some(reply))==
        read::pullback(rules,budget,vote)(prior,Some(reply.0+crate::wire_source::digits(reply.1,16))),
        p::frame_observer(public_view(rules,budget,vote))(prior,None)==vote(prior,None),
{}
pub proof fn paired<T>(d:t::Local<p::Row<T>>,keys:t::Local<blocks::Table>,
    rules:spec_fn(T)->read::Rule,budget:spec_fn(T)->nat,vote:spec_fn(T,Option<Seq<u8>>)->bool)
    requires forall|i:int|0<=i<d.len() ==> match #[trigger] d[i].0.1 {Some(pair)=>pair.valid(),None=>true},
    ensures ({
        let test=p::observer(p::prior_test(p::frame_observer(public_view(rules,budget,vote))));
        let h=492544nat; let l=p::ask::<T>(false); let r=p::ask::<T>(true);
        let a=t::real(d,keys,l,test,h,false);let b=t::real(d,keys,r,test,h,false);
        let ai=t::ideal(d,keys,l,test,h,false);let bi=t::ideal(d,keys,r,test,h,false);
        &&& ai==bi && t::dist(a,b)<=t::dist(a,ai)+t::dist(b,bi)
    }),
{p::stock_frame_gap(d,keys,public_view(rules,budget,vote));}
}
