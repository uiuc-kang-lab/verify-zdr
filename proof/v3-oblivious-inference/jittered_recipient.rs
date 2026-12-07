//! Lift offset overlap to the staged, adaptive two-arm recipient game.
use crate::{addressed::Address,deferred_publication as dep,release_jitter as jit,staged_output as st};
use vstd::prelude::*;

verus! {
// Clock and dispatch are explicit backend outputs. The host sees only P
// and the environment's own communications; probes use the protected pipe.
pub type Clock<S,A,C,P>=spec_fn(S,A,C)->(S,P,nat,bool,bool);
pub open spec fn gate<S,A,C,P>(net:Clock<S,A,C,P>,write:nat,close:nat)->st::Backend<S,A,C,P> {
    |s:S,a:A,c:C| {let (next,public,now,w,k)=net(s,a,c);
        (next,public,w && now>=write,k && now>=close)}
}

pub open spec fn left_vote<S,R,A,C,T,P>(owner:Address,page:nat,slots:nat,net:Clock<S,A,C,P>,
    z:dep::Trial<S,R,A,C,T,P>)->jit::Test {
    |x:nat,y:nat| dep::vote(owner,page,slots,gate(net,x,y),z.left,z.ls,z.lp,z.lc,z.env,z.host,z.test)==1
}
pub open spec fn right_vote<S,R,A,C,T,P>(owner:Address,page:nat,slots:nat,net:Clock<R,A,T,P>,
    z:dep::Trial<S,R,A,C,T,P>)->jit::Test {
    |x:nat,y:nat| dep::vote(owner,page,slots,gate(net,x,y),z.right,z.rs,z.rp,z.rc,z.env,z.host,z.test)==1
}

pub proof fn bound<S,R,A,C,T,P>(owner:Address,page:nat,slots:nat,left:Clock<S,A,C,P>,right:Clock<R,A,T,P>,
    a:jit::Targets,b:jit::Targets,z:dep::Trial<S,R,A,C,T,P>)
    requires dep::qualified(owner,page,slots,z),a.write.width==b.write.width>0,a.close.width==b.close.width>0,
    ensures ({
        let shared=jit::shared(a,b);
        let bad=|x:nat,y:nat| dep::charge(owner,page,slots,gate(left,x,y),gate(right,x,y),z)==1;
        let risk=(jit::area(a)-jit::area(shared)) as nat+jit::count(shared,bad);
        let actual=jit::count(a,left_vote(owner,page,slots,left,z));
        let ideal=jit::count(b,right_vote(owner,page,slots,right,z));
        &&& actual<=ideal+risk && ideal<=actual+risk && risk<=jit::area(a)
    }),
{
    let l=left_vote(owner,page,slots,left,z);let r=right_vote(owner,page,slots,right,z);
    let bad=|x:nat,y:nat| dep::charge(owner,page,slots,gate(left,x,y),gate(right,x,y),z)==1;
    assert forall|x:nat,y:nat| (#[trigger] l(x,y))!=r(x,y) implies bad(x,y) by {
        dep::both(owner,page,slots,z.weights,z.request,z.left,z.right,z.stop_l,z.stop_r,z.ls,z.rs,z.lp,z.rp,
            gate(left,x,y),gate(right,x,y),z.env,z.host,Seq::empty(),z.lc,z.rc);
    }
    jit::padded(a,b,l,r,bad);
}
}

verus! {
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(P)]
pub struct Setup<S,R,A,C,T,P> {
    pub trial:dep::Trial<S,R,A,C,T,P>,pub a:jit::Targets,pub b:jit::Targets,
}

pub open spec fn common_bad<S,R,A,C,T,P>(owner:Address,page:nat,slots:nat,
    left:Clock<S,A,C,P>,right:Clock<R,A,T,P>,s:Setup<S,R,A,C,T,P>)->nat {
    jit::count(jit::shared(s.a,s.b),|x:nat,y:nat|
        dep::charge(owner,page,slots,gate(left,x,y),gate(right,x,y),s.trial)==1)
}
pub open spec fn bounded(s:jit::Targets,t:jit::Targets)->bool {
    jit::separation(s.write.start,t.write.start)<=1_000_000 &&
    jit::separation(s.close.start,t.close.start)<=1_000_000
}
pub open spec fn supported(s:jit::Targets)->bool {
    s.write.width==256_000_000 && s.close.width==256_000_000
}

// If only a fraction p/n of shared pairs can still expose a public,
// admission or closure difference, the good-setup bound interpolates
// from 511/65536 to one. Arbitrarily displaced setups pay at most one.
pub proof fn conditional<S,R,A,C,T,P>(owner:Address,page:nat,slots:nat,left:Clock<S,A,C,P>,
    right:Clock<R,A,T,P>,s:Setup<S,R,A,C,T,P>,p:nat,n:nat)
    requires dep::qualified(owner,page,slots,s.trial),supported(s.a),supported(s.b),0<n,p<=n,
        bounded(s.a,s.b) ==> n*common_bad(owner,page,slots,left,right,s)<=p*jit::area(jit::shared(s.a,s.b)),
    ensures ({
        let x=jit::count(s.a,left_vote(owner,page,slots,left,s.trial));
        let y=jit::count(s.b,right_vote(owner,page,slots,right,s.trial));
        let den=65_536*n;
        let cost=jit::area(s.a)*(if bounded(s.a,s.b) {511*n+65_025*p} else {den});
        &&& den*x<=den*y+cost && den*y<=den*x+cost
    }),
{
    bound(owner,page,slots,left,right,s.a,s.b,s.trial);
    let a=jit::area(s.a);let k=jit::area(jit::shared(s.a,s.b));
    let e=common_bad(owner,page,slots,left,right,s);
    let risk=(a-k) as nat+e;
    let x=jit::count(s.a,left_vote(owner,page,slots,left,s.trial));
    let y=jit::count(s.b,right_vote(owner,page,slots,right,s.trial));
    if bounded(s.a,s.b) {
        jit::millisecond(s.a,s.b);
        assert(k<=a) by(nonlinear_arith)
            requires jit::shared(s.a,s.b).write.width<=s.a.write.width,
                jit::shared(s.a,s.b).close.width<=s.a.close.width,
                k==jit::shared(s.a,s.b).write.width*jit::shared(s.a,s.b).close.width,
                a==s.a.write.width*s.a.close.width;
        assert(65_536*n*risk<=a*(511*n+65_025*p)) by(nonlinear_arith)
            requires risk==a as int-k as int+e as int,n*e<=p*k,p<=n,65_536*(a-k)<=511*a;
    } else {assert(65_536*n*risk<=a*(65_536*n)) by(nonlinear_arith) requires risk<=a;}
    let cost=a*(if bounded(s.a,s.b) {511*n+65_025*p} else {65_536*n});
    assert(65_536*n*x<=65_536*n*y+cost && 65_536*n*y<=65_536*n*x+cost) by(nonlinear_arith)
        requires x<=y+risk,y<=x+risk,65_536*n*risk<=cost;
}
}

use crate::write_continuation::weighted;

verus! {
pub open spec fn qualifies<S,R,A,C,T,P>(owner:Address,page:nat,slots:nat,
    left:Clock<S,A,C,P>,right:Clock<R,A,T,P>,s:Setup<S,R,A,C,T,P>,p:nat,n:nat)->bool {
    dep::qualified(owner,page,slots,s.trial) && supported(s.a) && supported(s.b) &&
        (bounded(s.a,s.b) ==> n*common_bad(owner,page,slots,left,right,s)<=p*jit::area(jit::shared(s.a,s.b)))
}

pub proof fn application<S,R,A,C,T,P>(owner:Address,page:nat,slots:nat,
    left:Clock<S,A,C,P>,right:Clock<R,A,T,P>,rows:Seq<(Setup<S,R,A,C,T,P>,nat)>,p:nat,n:nat)
    requires 0<n,p<=n,forall|i:int| 0<=i<rows.len() ==> qualifies(owner,page,slots,left,right,
        (#[trigger] rows[i]).0,p,n),
    ensures ({
        let x=weighted(rows,|s:Setup<S,R,A,C,T,P>| jit::count(s.a,left_vote(owner,page,slots,left,s.trial)));
        let y=weighted(rows,|s:Setup<S,R,A,C,T,P>| jit::count(s.b,right_vote(owner,page,slots,right,s.trial)));
        let good=weighted(rows,|s:Setup<S,R,A,C,T,P>| if bounded(s.a,s.b) {1nat} else {0});
        let bad=weighted(rows,|s:Setup<S,R,A,C,T,P>| if bounded(s.a,s.b) {0nat} else {1});
        let cost=65_536_000_000_000_000nat*(good*(511*n+65_025*p)+bad*(65_536*n));
        &&& (65_536*n)*x<=(65_536*n)*y+cost && (65_536*n)*y<=(65_536*n)*x+cost
    }),
    decreases rows.len(),
{
    if rows.len()>0 {
        let (s,w)=rows[0];let rest=rows.drop_first();
        conditional(owner,page,slots,left,right,s,p,n);
        let x=jit::count(s.a,left_vote(owner,page,slots,left,s.trial));
        let y=jit::count(s.b,right_vote(owner,page,slots,right,s.trial));
        let good=|v:Setup<S,R,A,C,T,P>| if bounded(v.a,v.b) {1nat} else {0};
        let bad=|v:Setup<S,R,A,C,T,P>| if bounded(v.a,v.b) {0nat} else {1};
        let den=65_536*n;let reduced=511*n+65_025*p;
        let size=65_536_000_000_000_000nat;
        assert(jit::area(s.a)==size) by(nonlinear_arith) requires size==65_536_000_000_000_000,
            s.a.write.width==256_000_000,s.a.close.width==256_000_000,jit::area(s.a)==s.a.write.width*s.a.close.width;
        let cost=size*(good(s)*reduced+bad(s)*den);
        assert(den*x<=den*y+cost && den*y<=den*x+cost);
        assert forall|i:int| 0<=i<rest.len() implies qualifies(owner,page,slots,left,right,
            (#[trigger] rest[i]).0,p,n) by {assert(rest[i]==rows[i+1]);}
        application(owner,page,slots,left,right,rest,p,n);
        let l=|v:Setup<S,R,A,C,T,P>| jit::count(v.a,left_vote(owner,page,slots,left,v.trial));
        let r=|v:Setup<S,R,A,C,T,P>| jit::count(v.b,right_vote(owner,page,slots,right,v.trial));
        let u=weighted(rest,l);let v=weighted(rest,r);
        let g=weighted(rest,good);let b=weighted(rest,bad);
        let extra=size*((g+w*good(s))*reduced+(b+w*bad(s))*den);
        let old=size*(g*reduced+b*den);
        assert(extra==old+w*cost) by(nonlinear_arith)
            requires extra==size*((g+w*good(s))*reduced+(b+w*bad(s))*den),
                old==size*(g*reduced+b*den),cost==size*(good(s)*reduced+bad(s)*den);
        combine(den,w,x,y,u,v,cost,old);
        combine(den,w,y,x,v,u,cost,old);
    }
}

proof fn combine(d:nat,w:nat,x:nat,y:nat,u:nat,v:nat,c:nat,o:nat)
    requires d*x<=d*y+c,d*u<=d*v+o,
    ensures d*(u+w*x)<=d*(v+w*y)+(o+w*c),
{
    assert(w*(d*x)<=w*(d*y+c)) by(nonlinear_arith) requires d*x<=d*y+c,w>=0;
    assert(w*(d*y+c)==w*(d*y)+w*c && d*(u+w*x)==d*u+w*(d*x) && d*(v+w*y)==d*v+w*(d*y))
        by(nonlinear_arith);
}
}
