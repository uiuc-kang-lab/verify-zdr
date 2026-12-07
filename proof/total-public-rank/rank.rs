pub mod total_rank {
use super::*;
use application_prefix::{Word,TestCut};
use common_driver::Driver;
use online_law::{count,equal,split,score};
use online_prefix::{Counts,walk};
use stopped_public_observer::{cut,PublicRule,Watch,Rule};
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod,lemma_small_mod,lemma_mod_multiples_vanish};
verus! {
pub open spec fn space()->nat {0x100000000000000000000000000000000nat}

pub fn rank(draw:u128,total:u32)->(ticket:u32)
    requires total>0,
    ensures ticket as nat==draw as nat%total as nat,
            online_entropy::rank(common_driver::WORDS as nat,total as nat,ticket as nat)==Some(ticket as nat),
{
    let ticket=(draw % total as u128) as u32;
    proof {
        let w=total as nat;let n=common_driver::WORDS as nat;
        lemma_fundamental_div_mod(n as int,w as int);
        assert(n/w>=1) by {vstd::arithmetic::div_mod::lemma_div_non_zero(n as int,w as int);}
        assert(w<=n/w*w) by(nonlinear_arith) requires n/w>=1,w>0;
        lemma_small_mod(ticket as nat,w);
        assert(online_entropy::rank(n,w,ticket as nat)==Some(draw as nat%w));
    }
    ticket
}

pub fn observe<P,R:PublicRule<(),u32>>(driver:&Driver, prior:Vec<P>, draw:u128, bits:&[bool], rule:R)
  ->(result:(Vec<P>,Option<(Watch<(),u32,R>,Counts)>))
    requires driver.shape(),bits.len()<=u32::MAX,
    ensures result.0==prior, driver.total==0 ==> result.1.is_none(), driver.total>0 ==> {
        let r=|s:(),h:Word<u32>|rule.test(s,h);
        let p=walk(driver.table(),0,driver.total as nat,draw as nat % driver.total as nat,
                   bits@,(),r,cut((),r,Seq::empty()));
        &&& result.1.is_some()
        &&& ({let (watch,cost)=result.1.unwrap(); watch.view()==p.cut && cost.end==p.end
             && cost.probes==p.probes && cost.queries==p.queries
             && cost.queries<=bits.len() && cost.probes<=cost.queries*(driver.bound as nat)})
    },
{
    if driver.total==0 {return (prior,None);}
    let ticket=rank(draw,driver.total);
    driver.observe(prior,ticket,bits,rule)
}

pub fn observe_bytes<R:literal_decoder::LiteralRule>(driver:&Driver,book:&literal_decoder::Book,
     prior:&[stopped_public_observer::Item<stopped_public_observer::Transfer>],rule:&R,draw:u128,bits:&[bool])
     ->(out:literal_decoder::Outcome)
    requires driver.shape(),bits.len()<=u32::MAX,
    ensures ({
        let full=|s:(),h:Word<literal_observation::Full>|rule.test(h);
        let initial=cut((),full,literal_observation::raw(prior@));
        let fill=literal_decoder::compiled(book);
        let model=literal_observation::coarse(fill,full,initial);
        if driver.total==0 {out matches literal_decoder::Outcome::Rejected(p)
                    && literal_observation::raw(p@)==literal_observation::raw(prior@)}
        else {
            let actual=walk(driver.table(),0,driver.total as nat,draw as nat%driver.total as nat,
                            bits@,(),model,cut((),model,Seq::empty()));
            out matches literal_decoder::Outcome::Answer(data,end) && end==actual.end
                && data.state()==literal_observation::replay(fill,full,initial,actual.cut.seen)
        }
    }),
{
    let ticket=if driver.total==0 {0} else {rank(draw,driver.total)};
    literal_decoder::observe(driver,book,prior,rule,ticket,bits)
}

pub open spec fn side_bound(a:nat,w:nat,x:nat,n:nat,t:nat,sim:nat,d:int,m:nat,e:nat)->bool {
    let j=n%t;
    let allowance=t*n*(2*d+a*m+2*w*e)+2*a*w*j*(t-j);
    -allowance<=2*w*t*(n*x-a*sim)<=allowance
}

pub proof fn side(a:nat,w:nat,x:nat,coded:nat,u:nat,v:nat,n:nat,t:nat,sim:nat,d:int,m:nat,e:nat)
    requires t>0,-d<=w*coded-a*u<=d,u<=v+m,v<=u+m,x<=coded+e,coded<=x+e,
        ({let j=n%t; -(2*w*j*(t-j))<=2*w*t*sim-n*t*(u+v)<=2*w*j*(t-j)}),
    ensures side_bound(a,w,x,n,t,sim,d,m,e),
{
    let j=n%t;let err=2*w*t*sim-n*t*(u+v);
    let center=2*w*x-a*(u+v);let bound=2*d+a*m+2*w*e;
    assert(-bound<=center<=bound) by(nonlinear_arith)
        requires -d<=w*coded-a*u<=d,u<=v+m,v<=u+m,x<=coded+e,coded<=x+e,
                 center==2*w*x-a*(u+v),bound==2*d+a*m+2*w*e;
    assert(2*w*t*(n*x-a*sim)==n*t*center-a*err) by(nonlinear_arith)
        requires err==2*w*t*sim-n*t*(u+v),center==2*w*x-a*(u+v);
    assert(-n*t*bound<=n*t*center<=n*t*bound) by(nonlinear_arith) requires -bound<=center<=bound;
    assert(-(2*a*w*j*(t-j))<=a*err<=2*a*w*j*(t-j)) by(nonlinear_arith)
        requires -(2*w*j*(t-j))<=err<=2*w*j*(t-j),j<t;
    let budget=t*n*bound+2*a*w*j*(t-j);
    assert(budget==n*t*bound+2*a*w*j*(t-j)) by(nonlinear_arith)
        requires budget==t*n*bound+2*a*w*j*(t-j);
    assert(-(n*t*bound)==-n*t*bound) by(nonlinear_arith);
    assert(-budget<=n*t*center-a*err<=budget);

}

proof fn indicator_count(n:nat,f:spec_fn(nat)->nat)
    requires forall|i:nat|i<n ==> #[trigger]f(i)<=1,
    ensures count(n,f)<=n, decreases n,
{
    if n>0 {indicator_count((n-1)as nat,f);}
}

pub proof fn residues(n:nat,t:nat,f:spec_fn(nat)->nat)
    requires t>0,forall|i:nat|i<t ==> #[trigger]f(i)<=1,
    ensures ({
        let j=n%t;let bulk=n/t;let h=count(n,|x:nat|f(x%t));let z=count(t,f);
        &&& h==bulk*z+count(j,f)
        &&& -(j*(t-j))<=t*h-n*z<=j*(t-j)
    }),
{
    let k=n/t; let j=n%t;let full=k*t;let rest=(t-j) as nat;
    lemma_fundamental_div_mod(n as int,t as int);
    assert(full==t*k) by(nonlinear_arith) requires full==k*t;
    let g=|x:nat|f(x%t);
    online_entropy::complete_blocks(t,k,f);
    split(full,j,g);
    assert forall|i:nat|i<j implies #[trigger]g(full+i)==f(i) by {
        lemma_mod_multiples_vanish(k as int,i as int,t as int);
        lemma_small_mod(i,t);
    }
    equal(j,|i:nat|g(full+i),f);
    split(j,rest,f);
    indicator_count(j,f);
    let tail=|i:nat|f(j+i);
    assert forall|i:nat|i<rest implies #[trigger]tail(i)<=1 by {};
    indicator_count(rest,tail);
    let low=count(j,f);let high=count(rest,tail);
    let h=count(n,g);let z=count(t,f);
    assert(t*h-n*z==rest*low-j*high) by(nonlinear_arith)
        requires h==k*z+low,z==low+high,n==k*t+j,rest==t-j,j<t;
    assert(-(j*rest)<=rest*low-j*high<=j*rest) by(nonlinear_arith)
        requires low<=j, high<=rest;
}

/// The subset of ranks receiving one extra representative realizes the bound.
pub proof fn exact(n:nat,t:nat)
    requires 0<t,
    ensures ({let j=n%t;let high=|x:nat|if x<j {1nat}else{0nat};
       t*count(n,|x:nat|high(x%t))-n*count(t,high)==j*(t-j)}),
{
    let j=n%t;let k=n/t;let rest=(t-j) as nat;
    let high=|x:nat|if x<j {1nat}else{0nat};
    residues(n,t,high);split(j,rest,high);
    online_law::constant(j,high,1);
    online_law::constant(rest,|i:nat|high(j+i),0);
    lemma_fundamental_div_mod(n as int,t as int);
    let actual=count(n,|x:nat|high(x%t));
    assert(t*actual-n*count(t,high)==j*(t-j)) by(nonlinear_arith)
       requires actual==k*j+j,count(t,high)==j,n==t*k+j;
}

pub proof fn uniform_limit(t:nat)
    requires 0<t<=u32::MAX,
    ensures ({let j=space()%t; 0x4000000000000000000000000nat*j*(t-j)<t*space()}),
{
    let j=space()%t;
    assert(4*j*(t-j)<=t*t) by(nonlinear_arith) requires j<t;
    assert(316912650057057350374175801344nat*t<4*space()) by {};
    assert(316912650057057350374175801344nat*j*(t-j)<t*space()) by(nonlinear_arith)
        requires 4*j*(t-j)<=t*t,316912650057057350374175801344nat*t<4*space(),0<t;
}

pub open spec fn votes(table:online_prefix::Rows,t:nat,bits:Seq<bool>,rule:Rule<(),u32>,test:TestCut<u32>)->nat {
    count(space(),|draw:nat|score(walk(table,0,t,draw%t,bits,(),rule,cut((),rule,Seq::empty())),test))
}

pub proof fn calibrated(table:online_prefix::Rows,base:Law<Word<u32>>,l:Law<Word<u32>>,r:Law<Word<u32>>,
                        rule:Rule<(),u32>,bits:Seq<bool>,test:TestCut<u32>)
    requires weight(l)==weight(r)>0,common_driver::supported(table,base,l,r,rule,bits),
    ensures ({
        let w=weight(l);let t=weight(base);let n=space();let j=n%t;
        let v=|x:Word<u32>|test(cut((),rule,x));let u=stopped_public_law::yes(l,v);let b=stopped_public_law::yes(r,v);
        let sim=votes(table,t,bits,rule,test);
        -(2*w*j*(t-j))<=2*w*t*sim-n*t*(u+b)<=2*w*j*(t-j)
    }),
{
    let n=space();let t=weight(base);let w=weight(l);let j=n%t;
    let v=|x:Word<u32>|test(cut((),rule,x));let sum=stopped_public_law::yes(l,v)+stopped_public_law::yes(r,v);
    let z=stopped_public_law::yes(base,v);
    let f=|i:nat|score(walk(table,0,t,i,bits,(),rule,cut((),rule,Seq::empty())),test);
    common_driver::mixture(table,base,l,r,rule,bits,test,false);
    online_law::stopped_law(table,base,(),rule,bits,test);
    residues(n,t,f);
    let h=votes(table,t,bits,rule,test);let d=t*h-n*z;
    let g=|x:nat|f(x%t);
    assert(g =~= (|draw:nat|score(walk(table,0,t,draw%t,bits,(),rule,cut((),rule,Seq::empty())),test)));
    assert(count(n,g)==h);
    assert(count(t,f)==z);
    assert(-(j*(t-j))<=d<=j*(t-j));
    assert(2*w*t*h-n*t*sum==2*w*d) by(nonlinear_arith)
      requires d==t*h-n*z,2*w*z==t*sum;
    assert(-(2*w*j*(t-j))<=2*w*d<=2*w*j*(t-j)) by(nonlinear_arith)
      requires -(j*(t-j))<=d<=j*(t-j),j<t;
}
}
}
