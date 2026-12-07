// Included in the frozen stopped-issuer/packet application, after its two joined entry points.
pub mod packet_resource_frontier {
use super::*;
use packet_reduction::{Reduction,Seed,product,peak};
use packet_environment::{PacketOracle,emitted};
use trial_sampling::{Horizon,tickets};
use causal_coin_tree::Tape;
use query_driver::{Input,Call,calls};
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;
verus! {
pub type Log=Seq<Call>;
pub type Draw<L,G>=((L,Seed<G>),Tape);
pub open spec fn traces<L,M,U,A,B,V,G>(d:Reduction<L,M,U,A,B,V>,g:PacketOracle<G,u64>,h:Horizon)
    ->spec_fn(Draw<L,G>)->Log{
    |z:Draw<L,G>|emitted(d.answers(g,z.0.0,z.0.1,h,z.1))
}
// This equation converts per-run joint maxima into separate, possibly coalesced
// support tables. It does not need a cross-world pairing of observed executions.
pub proof fn individual<X>(xs:Law<X>,l:spec_fn(X)->Log,r:spec_fn(X)->Log,c:Input)
    ensures ({
        let f=|x:X|{let a=calls(l(x),c);let b=calls(r(x),c);if a>b{a}else{b}};
        let count=|p:Log|calls(p,c);
        let a=peak(pushforward(xs,l),count);let b=peak(pushforward(xs,r),count);
        peak(xs,f)==if a>b{a}else{b}
    }),decreases xs.len(),
{
    if xs.len()>0 {
        let p=xs.drop_last();individual(p,l,r,c);
        assert(pushforward(xs,l).drop_last() =~= pushforward(p,l));
        assert(pushforward(xs,r).drop_last() =~= pushforward(p,r));
        assert(pushforward(xs,l).last()==(l(xs.last().0),xs.last().1));
        assert(pushforward(xs,r).last()==(r(xs.last().0),xs.last().1));
    }
}
pub proof fn maxima<L,M,U,A,B,V,G>(d:Reduction<L,M,U,A,B,V>,g0:PacketOracle<G,u64>,g1:PacketOracle<G,u64>,
    ls:Law<L>,gs:Law<Seed<G>>,h:Horizon)
    ensures ({
        let xs=tickets(product(ls,gs),h.bits());let l=pushforward(xs,traces(d,g0,h));let r=pushforward(xs,traces(d,g1,h));
        let cap=packet_instance::counts(d,g0,g1,ls,gs,h);
        &&& weight(l)==weight(xs) && weight(r)==weight(xs)
        &&& forall|j:int|0<=j<7 ==> {
            let c=packet_instance::port(j);let f=|p:Log|calls(p,c);let a=peak(l,f);let b=peak(r,f);
            (#[trigger]cap[j])== if a>b{a}else{b}}
    }),
{
    let xs=tickets(product(ls,gs),h.bits());let left=traces(d,g0,h);let right=traces(d,g1,h);
    weighted_push(xs,left,|_:Log|0nat);weighted_push(xs,right,|_:Log|0nat);
    let cap=packet_instance::counts(d,g0,g1,ls,gs,h);
    assert forall|j:int|0<=j<7 implies ({
        let c=packet_instance::port(j);let f=|p:Log|calls(p,c);
        let a=peak(pushforward(xs,left),f);let b=peak(pushforward(xs,right),f);
        (#[trigger]cap[j])==if a>b{a}else{b}
    }) by{
        let c=packet_instance::port(j);individual(xs,left,right,c);
        let actual=|z:Draw<L,G>|{let x=d.channel(g0,z,h,c);let y=d.channel(g1,z,h,c);if x>y{x}else{y}};
        assert(actual =~= (|z:Draw<L,G>|{let x=calls(left(z),c);let y=calls(right(z),c);if x>y{x}else{y}}));
    }
}
pub open spec fn exposure(ts:Seq<packet_math::Term>,q:Seq<nat>,i:nat)->nat decreases ts.len(){
    if ts.len()==0 {0} else {
        let t=ts.last();exposure(ts.drop_last(),q,i)+if t.leaf==i{t.coefficient*packet_math::product(t.powers,q)}else{0nat}
    }
}
proof fn slope(ts:Seq<packet_math::Term>,q:Seq<nat>,v:Seq<nat>,i:nat,delta:nat)
    requires i<v.len(),packet_math::wf(ts,q.len(),v.len()),
    ensures packet_math::eval(ts,q,v.update(i as int,v[i as int]+delta))==
        packet_math::eval(ts,q,v)+exposure(ts,q,i)*delta,
    decreases ts.len(),
{
    if ts.len()>0{
        let u=v.update(i as int,v[i as int]+delta);let p=ts.drop_last();let t=ts.last();
        assert(t==ts[ts.len()-1]);
        assert forall|j:int|0<=j<p.len() implies ({
            let t=#[trigger]p[j];t.leaf<v.len() && packet_math::factors_valid(t.powers,q.len())}) by{assert(p[j]==ts[j]);}
        slope(p,q,v,i,delta);let factor=t.coefficient*packet_math::product(t.powers,q);
        if t.leaf==i{
            assert(factor*u[i as int]==factor*v[i as int]+factor*delta) by(nonlinear_arith)
                requires u[i as int]==v[i as int]+delta;
            assert((exposure(p,q,i)+factor)*delta==exposure(p,q,i)*delta+factor*delta) by(nonlinear_arith);
        } else {assert(u[t.leaf as int]==v[t.leaf as int]);}
    }else{assert(exposure(ts,q,i)==0);}
}
pub proof fn selected_slope(q:Seq<nat>,v:Seq<nat>,i:nat,delta:nat)
    requires q.len()==10,v.len()==38,i<38,
    ensures checked_packet_expression::reported(q,v.update(i as int,v[i as int]+delta))==
        checked_packet_expression::reported(q,v)+exposure(checked_packet_expression::terms(),q,i)*delta,
{
    let u=v.update(i as int,v[i as int]+delta);
    checked_packet_expression::selected(q,v);checked_packet_expression::selected(q,u);
    slope(checked_packet_expression::terms(),q,v,i,delta);
}
// eps is a floor, so equality at the next ticket is already too large.
pub proof fn threshold(w:nat,n:nat,d:nat,k:nat)
    requires d>0, k<w,
    ensures (packet_math::epsilon(w,n,d)<=k) == (w*n<(k+1)*d),
{
    packet_math::quantized(w,n,d);
    let x=packet_math::epsilon(w,n,d);
    if x<=k {
        assert((x+1)*d<=(k+1)*d) by(nonlinear_arith) requires x<=k;
    } else {
        assert((k+1)*d<=x*d) by(nonlinear_arith) requires k<x;
    }
}
// C is the known application guessing numerator before charging the packet game.
// This equivalence works for unequal active source masses and either guess direction.
pub proof fn frontier(a:nat,b:nat,w:nat,base:nat,num:nat,den:nat,target:nat,td:nat)
    requires a>0,b>0,w>0,den>0,td>0,base*td<=target,
    ensures ({
        let unit=(a*b)*td;let spare=(target-base*td) as nat;let k=spare/unit;
        let eps=packet_math::epsilon(w,num,den);
        ((base+(a*b)*eps)*td<=target)==(k>=w || w*num<(k+1)*den)
    }),
{
    let ab=a*b;let unit=ab*td;let spare=(target-base*td) as nat;
    assert(ab>0 && unit>0) by(nonlinear_arith) requires a>0,b>0,td>0,ab==a*b,unit==ab*td;
    let k=spare/unit;let rem=spare%unit;let e=packet_math::epsilon(w,num,den);
    lemma_fundamental_div_mod(spare as int,unit as int);assert(rem<unit);
    assert(unit*k==k*unit) by(nonlinear_arith);
    assert((base+ab*e)*td==base*td+e*unit) by(nonlinear_arith) requires unit==ab*td;
    if e<=k {
        assert(e*unit<=k*unit) by(nonlinear_arith) requires e<=k;
    } else{
        assert(e*unit>=unit*k+unit) by(nonlinear_arith) requires e>k;
    }
    packet_math::quantized(w,num,den);if k<w{threshold(w,num,den,k);}
}
pub open spec fn baseline(a:nat,b:nat,w:nat,dl:nat,dr:nat,lcap:nat,rcap:nat)->nat{
    a*b*w+b*dl+a*dr+a*b*(lcap+rcap)
}
pub proof fn application_target(a:nat,b:nat,w:nat,x:nat,y:nat,dl:nat,dr:nat,lcap:nat,rcap:nat,
    q:Seq<nat>,v:Seq<nat>,den:nat,num:nat,td:nat)
    requires a>0,b>0,w>0,den>0,td>0,q.len()==10,v.len()==38,
        issuer_packet_application::outcome(a,b,w,x,y,dl as int,dr as int,
            lcap+packet_math::epsilon(w,checked_packet_expression::reported(q,v),den)+rcap),
        ({let base=baseline(a,b,w,dl,dr,lcap,rcap);let target=(2*a*b*w)*num;
          let k=((target-base*td) as nat)/(a*b*td);
          base*td<=target && (k>=w || w*checked_packet_expression::reported(q,v)<(k+1)*den)}),
    ensures w*(x*b+(b-y)*a)*td<=2*a*b*w*num && w*((a-x)*b+y*a)*td<=2*a*b*w*num,
{
    let base=baseline(a,b,w,dl,dr,lcap,rcap);let target=2*a*b*w*num;let e=packet_math::epsilon(w,checked_packet_expression::reported(q,v),den);
    frontier(a,b,w,base,checked_packet_expression::reported(q,v),den,target,td);
    let ab=a*b;let cap=b*dl+ab*(lcap+e+rcap)+a*dr;
    assert(base+ab*e==ab*w+cap) by(nonlinear_arith)
        requires base==ab*w+b*dl+a*dr+ab*(lcap+rcap),cap==b*dl+ab*(lcap+e+rcap)+a*dr;
    assert(w*(x*b+(b-y)*a)<=base+ab*e && w*((a-x)*b+y*a)<=base+ab*e);
    assert(w*(x*b+(b-y)*a)*td<=(base+ab*e)*td) by(nonlinear_arith) requires w*(x*b+(b-y)*a)<=base+ab*e;
    assert(w*((a-x)*b+y*a)*td<=(base+ab*e)*td) by(nonlinear_arith) requires w*((a-x)*b+y*a)<=base+ab*e;
}

}
}
