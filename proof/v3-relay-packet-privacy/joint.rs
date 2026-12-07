//! The actual stopped V3 laws, evaluated with one environment, host and test.
use super::*;
use super::{reconstruction as rec,relays};
use v3_packet::{application::{nested,split,transfer},traffic as t};
use vstd::prelude::*;
verus! {
pub type Tag=relays::Tag;
pub type History=j::History<Wire<Tag>>;
pub type Replies=Seq<j::PrivateReply>;
pub type View=transfer::View<Replies>;
pub struct Codec {pub encode:spec_fn(History)->View,pub decode:spec_fn(View)->History}
#[verifier::reject_recursive_types(L)]
#[verifier::reject_recursive_types(U)]
#[verifier::reject_recursive_types(A)]
pub struct Observer<L,U,A> {
    pub step:Step<L,A,Tag>,pub ledger:Ledger<L>,pub env:j::Env<Wire<Tag>,U>,
    pub host:j::Host<Wire<Tag>,A>,pub test:j::Test<Wire<Tag>>,
}
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(U)]
#[verifier::reject_recursive_types(A)]
pub struct Side<S,C,U,A> {
    pub world:j::World<S,C,rec::Released<Tag>,U,A>,pub charge:rec::Actual<S,U,A,C>,
    pub law:prob::Law<(S,Seq<C>)>,pub draw:spec_fn(nat,nat)->(S,Seq<C>),
}
pub struct Reader {pub grants:v3_packet::application::Policy,pub fuel:nat,pub expand:transfer::Expand<Replies>}
pub open spec fn observer<L,U,A>(o:Observer<L,U,A>,k:Codec,d:Reader)->transfer::Experiment<Replies> {
    transfer::Experiment{policy:d.grants,fuel:d.fuel,expand:d.expand,
        test:|v:View|(o.test)(converted(o.step,o.ledger,o.host,(k.decode)(v)))}
}
pub open spec fn raw<L,U,A,S,C>(o:Observer<L,U,A>,s:Side<S,C,U,A>,z:(S,Seq<C>))->History {
    j::run(rec::protocol(s.world),pull_env(o.step,o.ledger,o.host,o.env),
        pull_host(o.step,o.ledger,o.host),z.0,seq![],z.1)
}
pub open spec fn cut<L,U,A,S,C>(o:Observer<L,U,A>,s:Side<S,C,U,A>,k:Codec)->split::Physical<Replies> {
    |i:nat,j:nat|(k.encode)(raw(o,s,(s.draw)(i,j)))
}
pub open spec fn codec_loss<L,U,A,S,C>(o:Observer<L,U,A>,s:Side<S,C,U,A>,k:Codec)->nat {
    split::mass(|i:nat,j:nat|{
        let h=raw(o,s,(s.draw)(i,j));t::vote((k.decode)((k.encode)(h))!=h)})
}
pub open spec fn sampled<L,U,A,S,C>(o:Observer<L,U,A>,s:Side<S,C,U,A>)->nat {
    split::mass(|i:nat,j:nat|t::vote((o.test)(converted(o.step,o.ledger,o.host,raw(o,s,(s.draw)(i,j))))))
}
pub open spec fn tally<L,U,A,S,C>(o:Observer<L,U,A>,s:Side<S,C,U,A>)->(nat,nat,nat) {
    rec::totals(s.world,s.charge,o.step,o.env,o.host,o.test,o.ledger,s.law)
}
proof fn roundtrip<L,U,A,S,C>(o:Observer<L,U,A>,s:Side<S,C,U,A>,k:Codec,d:Reader)
    ensures t::dist(sampled(o,s),split::accepted(observer(o,k,d),cut(o,s,k)))<=codec_loss(o,s,k),
{
    hide(raw);hide(converted);hide(split::mass);
    let a=|i:nat,j:nat|t::vote((o.test)(converted(o.step,o.ledger,o.host,raw(o,s,(s.draw)(i,j)))));
    let e=observer(o,k,d);let p=cut(o,s,k);
    let b=|i:nat,j:nat|t::vote((e.test)(p(i,j)));
    let z=|i:nat,j:nat|{let h=raw(o,s,(s.draw)(i,j));t::vote((k.decode)((k.encode)(h))!=h)};
    assert forall|i:nat,j:nat| i<v3_packet::split_law::width() && j<v3_packet::split_law::width()
        implies #[trigger] t::dist(a(i,j),b(i,j))<=z(i,j) by {}
    split::mass_bound(a,b,z);
}
proof fn bounded<X>(law:prob::Law<X>,vote:spec_fn(X)->nat)
    requires forall|x:X| #[trigger] vote(x)<=1,
    ensures prob::expectation(law,vote)<=prob::weight(law),decreases law.len(),
{
    if law.len()>0 {
        bounded(law.drop_last(),vote);let (x,w)=law.last();
        if vote(x)==0 {assert(w*vote(x)==0);}else{assert(vote(x)==1);}
    }
}
proof fn valid_vote<L,U,A,S,C>(o:Observer<L,U,A>,s:Side<S,C,U,A>)
    ensures tally(o,s).1<=prob::weight(s.law),
{
    hide(j::run);hide(converted);hide(rec::reached);
    let f=|z:(S,Seq<C>)|rec::score(s.world,s.charge,o.step,o.env,o.host,o.test,o.ledger,z);
    assert forall|z:(S,Seq<C>)| (#[trigger] f(z)).1<=1 by {}
    bounded(s.law,|z:(S,Seq<C>)|f(z).1);
}
pub open spec fn sampling<L,U,A,S,C>(o:Observer<L,U,A>,s:Side<S,C,U,A>)->nat {
    t::dist(split::denominator()*tally(o,s).1,prob::weight(s.law)*sampled(o,s))
}
pub open spec fn exterior<L,U,A,S,C>(p:nested::Program,o:Observer<L,U,A>,s:Side<S,C,U,A>,k:Codec,d:Reader,arm:bool)->nat {
    codec_loss(o,s,k)+nested::lost(p,observer(o,k,d),cut(o,s,k),arm)
}
pub open spec fn charge<L,U,A,S,C,T,K>(p:nested::Program,o:Observer<L,U,A>,r:Side<S,C,U,A>,s:Side<T,K,U,A>,k:Codec,d:Reader)->nat {
    let packet=transfer::observer(observer(o,k,d));
    let m=prob::weight(r.law);let n=prob::weight(s.law);
    n*sampling(o,r)+m*sampling(o,s)+m*n*(
        exterior(p,o,r,k,d,false)+nested::price(p,packet,true)+nested::price(p,packet,false)+exterior(p,o,s,k,d,true))
        +split::denominator()*(n*tally(o,r).2+m*tally(o,s).2)
}
proof fn sample_triangle(x:nat,m:nat,s:nat,l:nat,cost:nat)
    requires t::dist(s,l)<=cost,
    ensures t::dist(x,m*l)<=t::dist(x,m*s)+m*cost,
{
    assert(m*l<=m*s+m*cost && m*s<=m*l+m*cost) by(nonlinear_arith)
        requires l<=s+cost,s<=l+cost;
}
pub proof fn comparison<L,U,A,S,C,T,K>(p:nested::Program,o:Observer<L,U,A>,r:Side<S,C,U,A>,s:Side<T,K,U,A>,k:Codec,d:Reader)
    requires nested::legal(p),prob::weight(r.law)>0,prob::weight(s.law)>0,
    ensures split::denominator()*t::dist(tally(o,r).0*prob::weight(s.law),tally(o,s).0*prob::weight(r.law))<=charge(p,o,r,s,k,d),
{
    hide(raw);hide(observer);hide(nested::price);hide(split::denominator);hide(codec_loss);
    hide(sampled);hide(nested::lost);hide(cut);hide(split::accepted);hide(prob::weight);hide(rec::totals);
    let a=tally(o,r);let b=tally(o,s);let m=prob::weight(r.law);let n=prob::weight(s.law);
    let den=split::denominator();let e=observer(o,k,d);let l=cut(o,r,k);let u=cut(o,s,k);
    let lv=split::accepted(e,l);let rv=split::accepted(e,u);let packet=transfer::observer(e);
    let gap=t::dist(a.1*n,b.1*m);
    let pred=n*a.2+m*b.2;
    valid_vote(o,r);valid_vote(o,s);
    roundtrip(o,r,k,d);roundtrip(o,s,k,d);
    sample_triangle(den*a.1,m,sampled(o,r),lv,codec_loss(o,r,k));
    sample_triangle(den*b.1,n,sampled(o,s),rv,codec_loss(o,s,k));
    nested::physical(p,e,l,u,a.1,m,b.1,n);
    let price=nested::price(p,packet,true)+nested::price(p,packet,false);
    let bad=nested::lost(p,e,l,false)+nested::lost(p,e,u,true);
    let left=t::dist(den*a.1,m*lv);let right=t::dist(n*rv,den*b.1);
    assert(den*gap<=n*left+m*n*(price+bad)+m*right);
    assert(left<=sampling(o,r)+m*codec_loss(o,r,k) && right<=sampling(o,s)+n*codec_loss(o,s,k));
    let cap=n*sampling(o,r)+m*sampling(o,s)+m*n*(price+bad+codec_loss(o,r,k)+codec_loss(o,s,k));
    assert(den*gap<=cap) by(nonlinear_arith)
        requires den*gap<=n*left+m*n*(price+bad)+m*right,
            left<=sampling(o,r)+m*codec_loss(o,r,k),right<=sampling(o,s)+n*codec_loss(o,s,k),
            cap==n*sampling(o,r)+m*sampling(o,s)+m*n*(price+bad+codec_loss(o,r,k)+codec_loss(o,s,k));
    rec::compare(r.world,s.world,r.charge,s.charge,o.step,o.env,o.host,o.test,o.ledger,r.law,s.law,gap);
    assert(n*a.2==a.2*n && m*b.2==b.2*m) by(nonlinear_arith);
    assert(t::dist(a.0*n,b.0*m)<=gap+pred);
    assert(den*t::dist(a.0*n,b.0*m)<=cap+den*pred) by(nonlinear_arith)
        requires t::dist(a.0*n,b.0*m)<=gap+pred,den*gap<=cap;
}
pub proof fn independent_application<L,U,A,S,C,T,K>(p:nested::Program,o:Observer<L,U,A>,r:Side<S,C,U,A>,s:Side<T,K,U,A>,d:Reader)
    requires nested::legal(p),prob::weight(r.law)>0,prob::weight(s.law)>0,
        r.law==sampling_law::grid(v3_packet::split_law::width(),v3_packet::split_law::width(),r.draw),
        s.law==sampling_law::grid(v3_packet::split_law::width(),v3_packet::split_law::width(),s.draw),
    ensures ({
        let k=codec::application();let e=observer(o,k,d);let packet=transfer::observer(e);
        let m=prob::weight(r.law);let n=prob::weight(s.law);let den=split::denominator();
        let failures=n*tally(o,r).2+m*tally(o,s).2;
        let traffic=nested::price(p,packet,true)+nested::price(p,packet,false);
        let views=nested::lost(p,e,cut(o,r,k),false)+nested::lost(p,e,cut(o,s,k),true);
        &&& den*t::dist(tally(o,r).0*n,tally(o,s).0*m)<=m*n*(traffic+views)+den*failures
    }),
{
    hide(tally);hide(sampling);hide(nested::price);hide(nested::lost);hide(codec_loss);
    hide(observer);hide(split::denominator);hide(prob::weight);
    let k=codec::application();
    comparison(p,o,r,s,k,d);
    sampling_law::independent(o,r);sampling_law::independent(o,s);
    codec::faithful(o,r);codec::faithful(o,s);
}

}
#[path="joint_sampling.rs"]
pub mod sampling_law;
#[path="joint_codec.rs"]
pub mod codec;
