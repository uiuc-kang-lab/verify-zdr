//! Exact uniform-ticket mass for the entire stopped read history.
use crate::{read_slack_forecast as s,read_progress_forecast as r,progress_forecast as t,
    progress_forecast_game as game,isolated_counts as count,isolated_stream as st,joint as j};
use vstd::prelude::*;

verus! {
// Partition votes at the same boundary the unranking routine uses.
proof fn split_votes(f:spec_fn(nat)->bool,l:spec_fn(nat)->bool,r:spec_fn(nat)->bool,a:nat,b:nat)
    requires forall|i:nat| i<a ==> #[trigger] f(i)==l(i),
        forall|i:nat| i<b ==> #[trigger] r(i)==f(a+i),
    ensures t::votes(f,a+b)==t::votes(l,a)+t::votes(r,b),
    decreases a+b,
{
    if b>0 {split_votes(f,l,r,a,(b-1) as nat);}
    else if a>0 {split_votes(f,l,r,(a-1) as nat,0);}
}
pub proof fn equal_votes(f:spec_fn(nat)->bool,g:spec_fn(nat)->bool,n:nat)
    requires forall|i:nat| i<n ==> #[trigger] f(i)==g(i),
    ensures t::votes(f,n)==t::votes(g,n),
    decreases n,
{if n>0 {equal_votes(f,g,(n-1) as nat);}}
pub proof fn constant(f:spec_fn(nat)->bool,n:nat,b:bool)
    requires forall|i:nat| i<n ==> #[trigger] f(i)==b,
    ensures t::votes(f,n)==if b {n} else {0nat},
    decreases n,
{if n>0 {constant(f,(n-1) as nat,b);}}

pub open spec fn hits(y:nat,n:nat,w:nat,g:nat,keep:spec_fn(nat)->bool)->spec_fn(nat)->bool {
    |i:nat| {let (tail,got)=s::draw(s::Deck{yes:y,no:n,ticket:i},w);got==g && keep(tail.ticket)}
}
pub open spec fn product(y:nat,n:nat,w:nat,g:nat,keep:spec_fn(nat)->bool)->nat {
    let k=count::min(w,y+n);let m=(k-g) as nat;
    if g<=k && g<=y && m<=n {t::ways(g,m)*t::votes(keep,t::ways((y-g) as nat,(n-m) as nat))}
    else {0}
}
pub proof fn group(y:nat,n:nat,w:nat,g:nat,keep:spec_fn(nat)->bool)
    ensures t::votes(hits(y,n,w,g,keep),t::ways(y,n))==product(y,n,w,g,keep),
    decreases w,
{
    let f=hits(y,n,w,g,keep);let total=t::ways(y,n);
    let size=count::min(w,y+n);
    if g>size || g>y || size-g>n {
        assert forall|i:nat| i<total implies !#[trigger] f(i) by {
            s::conserved(s::Deck{yes:y,no:n,ticket:i},w);
        }
        constant(f,total,false);
        assert(product(y,n,w,g,keep)==0);
    } else if w==0 || y+n==0 {
        assert(g==0 && size==0);
        equal_votes(f,keep,total);
        assert(t::ways(0,0)==1);
        assert(product(y,n,w,0,keep)==t::ways(0,0)*t::votes(keep,t::ways(y,n))) by {
            assert(count::min(w,y+n)==0);
            assert((y-0) as nat==y && (n-0) as nat==n);
        }
        let z=t::votes(keep,total);
        assert(t::ways(0,0)*z==z) by(nonlinear_arith) requires t::ways(0,0)==1;
        assert(product(y,n,w,g,keep)==product(y,n,w,0,keep));
    } else {
        let a=if n>0 {t::ways(y,(n-1) as nat)} else {0nat};
        let b=if y>0 {t::ways((y-1) as nat,n)} else {0nat};
        let prev=(w-1) as nat;
        let l=hits(y,(n-1) as nat,prev,g,keep);
        let right=hits((y-1) as nat,n,prev,(g-1) as nat,keep);
        let rr=|i:nat|g>0 && right(i);
        assert(total==a+b);
        assert forall|i:nat| i<a implies #[trigger] f(i)==l(i) by {};
        assert forall|i:nat| i<b implies #[trigger] rr(i)==f(a+i) by {};
        split_votes(f,l,rr,a,b);
        if n>0 {group(y,(n-1) as nat,prev,g,keep);}
        if g>0 && y>0 {equal_votes(rr,right,b);group((y-1) as nat,n,prev,(g-1) as nat,keep);}
        else {constant(rr,b,false);}
        let k=count::min(w,y+n);let m=(k-g) as nat;
        assert(g<=k && g<=y && m<=n);
        {
            let z=t::votes(keep,t::ways((y-g) as nat,(n-m) as nat));
            let u=if m>0 {t::ways(g,(m-1) as nat)} else {0nat};
            let v=if g>0 {t::ways((g-1) as nat,m)} else {0nat};
            assert(t::votes(l,a)==u*z);
            assert(t::votes(rr,b)==v*z);
            assert(t::ways(g,m)==u+v);
            assert((u+v)*z==u*z+v*z) by(nonlinear_arith);
            assert(product(y,n,w,g,keep)==(u+v)*z);
            assert(t::votes(f,total)==t::votes(l,a)+t::votes(rr,b));
        }
    }
}

pub open spec fn mass<A,O>(v:t::History<r::Key<A,O>,nat>,low:nat,y:nat,n:nat)->nat decreases v.len() {
    if v.len()==0 {t::ways(y,n)} else {
        let (q,next)=v.first();let g=(next-low) as nat;let k=count::min(s::width(q),y+n);let m=(k-g) as nat;
        if next>=low && g<=k && g<=y && m<=n {
            t::ways(g,m)*mass(v.drop_first(),next,(y-g) as nat,(n-m) as nat)
        } else {0}
    }
}
pub proof fn exact<A,O>(v:t::History<r::Key<A,O>,nat>,low:nat,y:nat,n:nat)
    ensures t::votes(|i:nat|s::follows(s::Deck{yes:y,no:n,ticket:i},v,low),t::ways(y,n))==mass(v,low,y,n),
    decreases v.len(),
{
    let f=|i:nat|s::follows(s::Deck{yes:y,no:n,ticket:i},v,low);let total=t::ways(y,n);
    if v.len()==0 {constant(f,total,true);}
    else {
        let (q,next)=v.first();let w=s::width(q);let k=count::min(w,y+n);let g=(next-low) as nat;let m=(k-g) as nat;
        if next<low {constant(f,total,false);}
        else {
            let y1=(y-g) as nat;let n1=(n-m) as nat;
            let keep=|ticket:nat|s::follows(s::Deck{yes:y1,no:n1,ticket},v.drop_first(),next);
            assert forall|i:nat| i<total implies #[trigger] f(i)==hits(y,n,w,g,keep)(i) by {
                s::conserved(s::Deck{yes:y,no:n,ticket:i},w);
            }
            equal_votes(f,hits(y,n,w,g,keep),total);group(y,n,w,g,keep);
            if g<=k && g<=y && m<=n {exact(v.drop_first(),next,y1,n1);}
        }
    }
}

// If both full histories match, every reached row had matching residual
// observations, deliveries and read count. Unequal tape lengths matter
// only while the environment still asks to continue.
proof fn reflect<S,C,A,O,F,N,V,K,D,L>(w:j::World<S,C,r::Row<O>,st::Request,A>,
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,b:j::Publish<N,A,D,L,V,r::Residual<O>>,
    env:j::Env<r::Row<O>,st::Request>,host:j::Host<r::Row<O>,A>,s0:S,fs:F,ms:N,h:j::History<r::Row<O>>,
    low:nat,deck:s::Deck,lc:Seq<C>,rc:Seq<(K,V)>)
    requires j::run(w,env,host,s0,h,lc)==j::run(j::ideal(s::propose(p),fun,s::publish(b)),env,host,(fs,(ms,deck)),h,rc),
    ensures game::residual(w,j::ideal(p,fun,b),env,host,s0,(fs,ms),h,lc,rc)
        && s::follows(deck,game::path(w,env,host,s0,h,low,lc),low),
    decreases lc.len(),
{
    if let Some(cmd)=env(h) {
        let sim=j::ideal(s::propose(p),fun,s::publish(b));let z=(fs,(ms,deck));
        let end=j::run(w,env,host,s0,h,lc);
        if rc.len()>0 {
            let (next,row)=j::advance(sim,host,z,h,cmd,rc[0]);
            j::retains(sim,env,host,next,h.push(row),rc.skip(1));
            assert(h.push(row)[h.len() as int]==row);
            assert(h.push(row).is_prefix_of(end));
            assert(end[h.len() as int]==row);
            assert(end.len()>h.len());
        }
        if lc.len()>0 {
            let (next,row)=j::advance(w,host,s0,h,cmd,lc[0]);
            j::retains(w,env,host,next,h.push(row),lc.skip(1));
            assert(h.push(row)[h.len() as int]==row);
            assert(h.push(row).is_prefix_of(end));
            assert(end[h.len() as int]==row);
            assert(end.len()>h.len());
            let (other,simrow)=j::advance(sim,host,z,h,cmd,rc[0]);
            assert(row==simrow);
            let n=low+row.public.0;
            assert(game::path(w,env,host,s0,h,low,lc).drop_first() =~=
                game::path(w,env,host,next,h.push(row),n,lc.skip(1)));
            reflect(w,p,fun,b,env,host,next,other.0,other.1.0,h.push(row),n,other.1.1,lc.skip(1),rc.skip(1));
        }
    }
}
proof fn count_agreement<H>(actual:H,sim:spec_fn(nat)->H,test:spec_fn(H)->bool,n:nat)
    ensures ({
        let equal=t::votes(|i:nat|sim(i)==actual,n);
        let accept=t::votes(|i:nat|test(sim(i)),n);
        &&& equal<=n && accept<=n
        &&& if test(actual) {equal<=accept} else {equal+accept<=n}
    }),
    decreases n,
{if n>0 {count_agreement(actual,sim,test,(n-1) as nat);}}

pub proof fn application<S,C,A,O,F,N,V,K,D,L>(w:j::World<S,C,r::Row<O>,st::Request,A>,
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,b:j::Publish<N,A,D,L,V,r::Residual<O>>,
    env:j::Env<r::Row<O>,st::Request>,host:j::Host<r::Row<O>,A>,s0:S,fs:F,ms:N,
    lc:Seq<C>,rc:Seq<(K,V)>,slack:nat,test:j::Test<r::Row<O>>,weight:nat)
    ensures ({
        let actual=j::run(w,env,host,s0,seq![],lc);
        let runs=|k:nat|j::run(j::ideal(s::propose(p),fun,s::publish(b)),env,host,(fs,(ms,s::initial(slack,k))),seq![],rc);
        let m=if game::residual(w,j::ideal(p,fun,b),env,host,s0,(fs,ms),seq![],lc,rc) {
            mass(game::path(w,env,host,s0,seq![],0,lc),0,16,slack)
        } else {0nat};
        let n=t::ways(16,slack);
        &&& t::votes(|k:nat|runs(k)==actual,n)==m
        &&& t::count_credit(t::Vote{weight,original:test(actual),predicted:|k|test(runs(k)),base:0,length:m},n)
    }),
{
    let h=Seq::empty();let actual=j::run(w,env,host,s0,h,lc);
    let runs=|k:nat|j::run(j::ideal(s::propose(p),fun,s::publish(b)),env,host,(fs,(ms,s::initial(slack,k))),h,rc);
    let equal=|k:nat|runs(k)==actual;
    let v=game::path(w,env,host,s0,h,0,lc);let n=t::ways(16,slack);
    let good=game::residual(w,j::ideal(p,fun,b),env,host,s0,(fs,ms),h,lc,rc);
    let follows=|k:nat|s::follows(s::initial(slack,k),v,0);
    assert forall|k:nat| k<n implies #[trigger] equal(k)==(good && follows(k)) by {
        if equal(k) {reflect(w,p,fun,b,env,host,s0,fs,ms,h,0,s::initial(slack,k),lc,rc);}
        if good && follows(k) {s::replay(w,p,fun,b,env,host,s0,fs,ms,h,0,s::initial(slack,k),lc,rc);}
    }
    if good {
        equal_votes(equal,follows,n);
        exact(v,0,16,slack);
        assert(follows =~= (|i:nat|s::follows(s::Deck{yes:16,no:slack,ticket:i},v,0)));
        assert(t::votes(equal,n)==mass(v,0,16,slack));
    } else {constant(equal,n,false);}
    assert(equal =~= (|i:nat|runs(i)==actual));
    count_agreement(actual,runs,test,n);
}

pub struct TapePair<S,C,F,N,K,V> {
    pub weight:nat, pub real_state:S, pub functionality:F, pub simulator:N,
    pub real_coins:Seq<C>, pub ideal_coins:Seq<(K,V)>,
}
pub open spec fn trial<S,C,A,O,F,N,V,K,D,L>(w:j::World<S,C,r::Row<O>,st::Request,A>,
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,b:j::Publish<N,A,D,L,V,r::Residual<O>>,
    env:j::Env<r::Row<O>,st::Request>,host:j::Host<r::Row<O>,A>,test:j::Test<r::Row<O>>,
    pair:TapePair<S,C,F,N,K,V>,slack:nat)->t::Vote {
    let s0=pair.real_state;let fs=pair.functionality;let ms=pair.simulator;
    let lc=pair.real_coins;let rc=pair.ideal_coins;let h=Seq::empty();
    let sim=j::ideal(s::propose(p),fun,s::publish(b));
    let good=game::residual(w,j::ideal(p,fun,b),env,host,s0,(fs,ms),h,lc,rc);
    t::Vote{weight:pair.weight,original:test(j::run(w,env,host,s0,h,lc)),
        predicted:|k|test(j::run(sim,env,host,(fs,(ms,s::initial(slack,k))),h,rc)),
        base:0,length:if good {mass(game::path(w,env,host,s0,h,0,lc),0,16,slack)} else {0}}
}

pub proof fn paired_bound<S,C,A,O,F,N,V,K,D,L>(w:j::World<S,C,r::Row<O>,st::Request,A>,
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,b:j::Publish<N,A,D,L,V,r::Residual<O>>,
    env:j::Env<r::Row<O>,st::Request>,host:j::Host<r::Row<O>,A>,test:j::Test<r::Row<O>>,
    pairs:Seq<TapePair<S,C,F,N,K,V>>,slack:nat)
    ensures ({
        let rows=pairs.map(|_,pair|trial(w,p,fun,b,env,host,test,pair,slack));
        let (total,common,real_votes,ideal_votes)=t::weights(rows,t::ways(16,slack));
        &&& common<=total
        &&& real_votes+common<=ideal_votes+total && ideal_votes+common<=real_votes+total
    }),
{
    let rows=pairs.map(|_,pair|trial(w,p,fun,b,env,host,test,pair,slack));let n=t::ways(16,slack);
    assert forall|i:int| 0<=i<rows.len() implies t::count_credit(#[trigger] rows[i],n) by {
        let pair=pairs[i];let h=Seq::empty();
        let runs=|k:nat|j::run(j::ideal(s::propose(p),fun,s::publish(b)),env,host,
            (pair.functionality,(pair.simulator,s::initial(slack,k))),h,pair.ideal_coins);
        assert(rows[i].predicted =~= (|k:nat|test(runs(k))));
        application(w,p,fun,b,env,host,pair.real_state,pair.functionality,pair.simulator,
            pair.real_coins,pair.ideal_coins,slack,test,pair.weight);
    }
    t::weighted_test_bound(rows,n);
}
}
