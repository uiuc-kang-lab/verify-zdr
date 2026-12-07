//! Bound the source-generated receipt query and prove its monitor has the released game's marginal.
use vstd::prelude::*;
use crate::{binding_game as game,binding_monitor as mon,composition::Transport,finite_oracle::{self as dist,Choice,Law},
    nitro_client::{Authority,Initiator},online_distribution as mass,online_extract as extract,
    online_oracle::{self as oracle,Algorithms,Bytes,Keys,Limits,State,Answer},online_entropy::{self as entropy,Inputs},online_policy::{self as policy,Next,Program}};
verus! {
pub struct Marked {pub oracle:State,pub source_hit:bool,pub unmatched:bool}
pub open spec fn mark(t:State,seen:bool,miss:bool)->Marked {Marked {oracle:t,source_hit:seen,unmatched:miss}}
pub open spec fn valid(f:Algorithms,k:Keys,b:Limits,x:Marked)->bool {
    oracle::legal(f,b,x.oracle) && policy::visible(f,x.oracle) &&
    (x.source_hit ==> x.unmatched || game::lost(x.oracle.calls,oracle::curve(f,k),oracle::hash(f,k)))
}
pub open spec fn flags<T:Transport,A:Authority,N:Initiator>(f:Algorithms,k:Keys,b:Limits,p:Program<T>,x:Marked)->(bool,bool) {
    let s=x.oracle;
    match p(k,s.view) {Next::Receipt(observed)=>match policy::selected::<T,A,N>(observed) {
        None=>(x.source_hit,x.unmatched),Some(q)=>(true,x.unmatched || !mon::attested::<A,N,T>(observed)
            || observed.audit.unwrap().archive!=oracle::archive(s) || extract::request(f,b,s,q) is None
            || !extract::primitive_match::<A,N>(f,k,q)),
    },_=>(x.source_hit,x.unmatched)}
}
pub open spec fn tracker<T:Transport,A:Authority,N:Initiator>(f:Algorithms,k:Keys,b:Limits,p:Program<T>)->spec_fn(Marked)->Choice<Marked,Bytes,Bytes> {
    |x:Marked| {
        let m=oracle::driver(f,k,b,policy::public_driver::<T,A,N>(b,p));let (seen,missed)=flags::<T,A,N>(f,k,b,p,x);
        match m(x.oracle) {
            Choice::Determined(s)=>Choice::Determined(mark(s,seen,missed)),
            Choice::Leaf(next)=>Choice::Leaf(|l:Bytes| mark(next(l),seen,missed)),
            Choice::Signature(next)=>Choice::Signature(|r:Bytes| mark(next(r),seen,missed)),
        }
    }
}
proof fn loss_prefix(c:Seq<game::Call>,d:Seq<game::Call>,v:game::Verify,h:game::Hash256)
    requires c.len()<=d.len(),d.take(c.len() as int)==c,game::lost(c,v,h),
    ensures game::lost(d,v,h),
{
    let (i,q)=choose|i:int,q:mon::Query| 0<=i<c.len() && c[i]==game::Call::Submit(q)
        && #[trigger] game::alarm(game::before(c,i),q,v,h);
    assert(d.take(i) =~= c.take(i));assert(d[i]==c[i]);
    assert(game::alarm(game::before(d,i),q,v,h));
}
pub proof fn transition<T:Transport,A:Authority,N:Initiator>(f:Algorithms,k:Keys,b:Limits,p:Program<T>,x:Marked,l:Bytes,r:Bytes)
    requires valid(f,k,b,x),
    ensures valid(f,k,b,dist::advance(tracker::<T,A,N>(f,k,b,p)(x),l,r)),
{
    let m=oracle::driver(f,k,b,policy::public_driver::<T,A,N>(b,p));let s=x.oracle;
    let y=dist::advance(tracker::<T,A,N>(f,k,b,p)(x),l,r);let t=dist::advance(m(s),l,r);
    let op=policy::public_driver::<T,A,N>(b,p)(k,s.view);let h=oracle::hash(f,k);let v=oracle::curve(f,k);
    match m(s) {Choice::Determined(_)=>{},Choice::Leaf(_)=>{},Choice::Signature(_)=>{}}
    assert(y.oracle==t);
    oracle::preserves(f,k,b,s,op,l,r);policy::public_step(f,k,b,s,op,l,r);
    if game::lost(s.calls,v,h) {
        if t.calls!=s.calls {assert(t.calls.drop_last() =~= s.calls);assert(t.calls.take(s.calls.len() as int) =~= s.calls);}
        else {assert(t.calls.take(s.calls.len() as int) =~= s.calls);}
        loss_prefix(s.calls,t.calls,v,h);
    }
    if let Next::Receipt(obs)=p(k,s.view) {
        if let Some(q)=policy::selected::<T,A,N>(obs) {if !y.unmatched {
            policy::source_submission::<T,A,N>(f,k,b,s,p,obs,q,l,r);
        }}
    }
}
pub open spec fn start()->Marked {mark(oracle::initial(),false,false)}
pub open spec fn seen()->spec_fn(Marked)->nat {|x:Marked| if x.source_hit {1nat}else{0nat}}
pub open spec fn miss()->spec_fn(Marked)->nat {|x:Marked| if x.unmatched {1nat}else{0nat}}
pub open spec fn game_win(f:Algorithms,k:Keys)->spec_fn(State)->nat {
    |s:State| if game::lost(s.calls,oracle::curve(f,k),oracle::hash(f,k)) {1nat}else{0nat}
}
pub open spec fn oracle_state()->spec_fn(Marked)->State {|x:Marked| x.oracle}
/// The left side counts applications that actually selected a game query. The
/// right side runs the independent demand-sampled oracle without the marks.
pub proof fn game_bound<T:Transport,A:Authority,N:Initiator>(ls:Law<Bytes>,rs:Law<Bytes>,f:Algorithms,
    k:Keys,b:Limits,p:Program<T>,n:nat)
    ensures ({
        let t=tracker::<T,A,N>(f,k,b,p);let m=oracle::driver(f,k,b,policy::public_driver::<T,A,N>(b,p));
        dist::run(true,ls,rs,t,n,seen())(start())<=dist::run(false,ls,rs,m,n,game_win(f,k))(oracle::initial())+
            dist::run(true,ls,rs,t,n,miss())(start())
    }),
{
    let t=tracker::<T,A,N>(f,k,b,p);let m=oracle::driver(f,k,b,policy::public_driver::<T,A,N>(b,p));let v=|x:Marked| valid(f,k,b,x);
    let proj=oracle_state();let win=game_win(f,k);let loss=|x:Marked| win(proj(x));
    assert forall|x:Marked,l:Bytes,r:Bytes| v(x) implies #[trigger] v(dist::advance(t(x),l,r)) by {
        transition::<T,A,N>(f,k,b,p,x,l,r);
    }
    assert forall|x:Marked,l:Bytes,r:Bytes| #[trigger] proj(dist::advance(t(x),l,r))==dist::advance(m(proj(x)),l,r) by {
        match m(x.oracle) {Choice::Determined(_)=>{},Choice::Leaf(_)=>{},Choice::Signature(_)=>{}}
    }
    assert forall|x:Marked| v(x) implies #[trigger] seen()(x)<=loss(x)+miss()(x) by {};
    oracle::initial_legal(f,b);policy::initial_visible(f);
    mass::bound(ls,rs,t,n,start(),v,seen(),loss,miss());
    mass::projected(ls,rs,t,m,proj,n,win,start());dist::marginal(ls,rs,m,n,win);
}

pub type Statistic=spec_fn(Bytes,Bytes,Bytes)->nat;
pub open spec fn aux(z:Inputs,g:Statistic,h:Bytes,k:Bytes)->nat {dist::expectation(z.adversary,|a:Bytes| g(h,k,a))}
pub open spec fn keyed(z:Inputs,g:Statistic,h:Bytes)->nat {dist::expectation(z.h256,|k:Bytes| aux(z,g,h,k))}
pub open spec fn average(z:Inputs,g:Statistic)->nat {dist::expectation(z.h384,|h:Bytes| keyed(z,g,h))}
proof fn average_bound(z:Inputs,f:Statistic,g:Statistic,u:Statistic)
    requires forall|h:Bytes,k:Bytes,a:Bytes| #[trigger] f(h,k,a)<=g(h,k,a)+u(h,k,a),
    ensures average(z,f)<=average(z,g)+average(z,u),
{
    let a=|h:Bytes| keyed(z,f,h);let b=|h:Bytes| keyed(z,g,h);let c=|h:Bytes| keyed(z,u,h);
    assert forall|h:Bytes| #[trigger] a(h)<=b(h)+c(h) by {
        let x=|k:Bytes| aux(z,f,h,k);let y=|k:Bytes| aux(z,g,h,k);let w=|k:Bytes| aux(z,u,h,k);
        assert forall|k:Bytes| #[trigger] x(k)<=y(k)+w(k) by {
            mass::expectation_bound(z.adversary,|a:Bytes| f(h,k,a),|a:Bytes| g(h,k,a),|a:Bytes| u(h,k,a));
        }
        mass::expectation_bound(z.h256,x,y,w);
    }
    mass::expectation_bound(z.h384,a,b,c);
}
pub open spec fn game_flag()->spec_fn(Keys,Bytes,Seq<Answer>,bool)->bool {|_:Keys,_:Bytes,_:Seq<Answer>,loss:bool| loss}
pub open spec fn source_measure<T:Transport,A:Authority,N:Initiator>(z:Inputs,f:Algorithms,b:Limits,
    p:spec_fn(Bytes)->Program<T>,n:nat,test:spec_fn(Marked)->nat)->Statistic {
    |h:Bytes,k:Bytes,a:Bytes| dist::run(true,z.leaf,z.signing,tracker::<T,A,N>(f,Keys{family384:h,family256:k},b,p(a)),n,test)(start())
}
pub proof fn joint_bound<T:Transport,A:Authority,N:Initiator>(z:Inputs,f:Algorithms,b:Limits,p:spec_fn(Bytes)->Program<T>,n:nat)
    ensures ({
        let actor=|a:Bytes| policy::public_driver::<T,A,N>(b,p(a));
        average(z,source_measure::<T,A,N>(z,f,b,p,n,seen()))<=entropy::experiment(false,z,f,b,actor,n,game_flag())+
            average(z,source_measure::<T,A,N>(z,f,b,p,n,miss()))
    }),
{
    let actor=|a:Bytes| policy::public_driver::<T,A,N>(b,p(a));
    let src=source_measure::<T,A,N>(z,f,b,p,n,seen());let bad=source_measure::<T,A,N>(z,f,b,p,n,miss());
    let test=game_flag();let g=|h:Bytes,k:Bytes,a:Bytes| entropy::value(false,z,f,b,actor,n,test,h,k,a);
    assert forall|h:Bytes,k:Bytes,a:Bytes| #[trigger] src(h,k,a)<=g(h,k,a)+bad(h,k,a) by {
        let keys=Keys{family384:h,family256:k};let scored=|s:State| if test(keys,a,s.view,game::lost(s.calls,oracle::curve(f,keys),oracle::hash(f,keys))) {1nat}else{0nat};
        assert(scored =~= game_win(f,keys));game_bound::<T,A,N>(z.leaf,z.signing,f,keys,b,p(a),n);
    }
    average_bound(z,src,g,bad);
    let x=|h:Bytes| keyed(z,g,h);let y=|h:Bytes| entropy::from256(false,z,f,b,actor,n,test,h);
    assert forall|h:Bytes| #[trigger] x(h)==y(h) by {
        let u=|k:Bytes| aux(z,g,h,k);let v=|k:Bytes| entropy::from_aux(false,z,f,b,actor,n,test,h,k);
        assert forall|k:Bytes| #[trigger] u(k)==v(k) by {
            dist::agree(z.adversary,|a:Bytes| g(h,k,a),|a:Bytes| entropy::value(false,z,f,b,actor,n,test,h,k,a));
        }
        dist::agree(z.h256,u,v);
    }
    dist::agree(z.h384,x,y);
}
}
