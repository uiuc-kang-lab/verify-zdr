//! Both complete physical instruction-count laws, the same observer and two stopped attested sessions.
use super::*;
use v3_packet::{physical_arm as arm,count_wire as wire,probability::Population,noise,application::nested,traffic as t,allocations as alloc,source_mass as mass,key_law::tickets as bank,shared_issuer as issuer};
verus! {
pub open spec fn released<L,U,A,S,C>(o:Observer<L,U,A>,side:Side<S,C,U,A>,law:prob::Law<(S,Seq<C>)>)->alloc::Law<View> {
    Seq::new(law.len(),|i:int|(codec::encode(raw(o,side,law[i].0)),law[i].1))
}
proof fn projection<L,U,A,S,C>(o:Observer<L,U,A>,side:Side<S,C,U,A>,d:Reader,law:prob::Law<(S,Seq<C>)>)
    ensures ({
        let rows=released(o,side,law);let e=observer(o,codec::application(),d);
        let v=|z:(S,Seq<C>)|rec::score(side.world,side.charge,o.step,o.env,o.host,o.test,o.ledger,z).1;
        &&& alloc::units(rows)==prob::weight(law) && alloc::ballots(rows,e.test)==prob::expectation(law,v)
    }),decreases law.len(),
{
    hide(j::run);hide(codec::encode);hide(codec::decode);hide(converted);
    reveal_with_fuel(prob::expectation,2);
    let rows=released(o,side,law);let e=observer(o,codec::application(),d);
    if law.len()>0 {
        let z=law.last().0;let w=law.last().1;let h=raw(o,side,z);
        projection(o,side,d,law.drop_last());
        assert(rows.drop_last() =~= released(o,side,law.drop_last()));
        assert(rows.last()==(codec::encode(h),w));
        codec::protocol_rows(side.world,pull_env(o.step,o.ledger,o.host,o.env),pull_host(o.step,o.ledger,o.host),z.0,seq![],z.1);
        codec::inverse(h);
        let f=|z:(S,Seq<C>)|rec::score(side.world,side.charge,o.step,o.env,o.host,o.test,o.ledger,z).1;
        assert(t::vote((e.test)(rows.last().0))==f(z));
        assert(prob::expectation(law,f)==prob::expectation(law.drop_last(),f)+w*f(z));
    }else{assert(rows.len()==0);}
}
pub open spec fn supported<P:noise::Primitives,L,U,A,S,C,X,Q>(a:Population,b:Population,o:Observer<L,U,A>,
    side:Side<S,C,U,A>,d:Reader,job:arm::Arm<X,Q,Replies>,z:alloc::Allocate)->bool {
    let rows=released(o,side,side.law);let e=observer(o,codec::application(),d);
    &&& issuer::admitted::<P,X,Q>(a,b,job.start)
    &&& alloc::good(a,b,rows,z,|i:nat,j:nat|arm::stopped::<P,X,Q,Replies>(a,b,job,i,j,true))
    &&& job.known==alloc::col(rows.len(),z) && job.other==alloc::extra(a,b,rows,z,e.test)
    &&& forall|i:nat,j:nat|i<bank::size(a) && j<bank::size(b) ==>
        #[trigger] (job.known)(i,j)<=mass::copies(mass::mass(a,b),prob::weight(side.law))(i,j)
}
proof fn certify<P:noise::Primitives,L,U,A,S,C,X,Q>(a:Population,b:Population,o:Observer<L,U,A>,
    side:Side<S,C,U,A>,d:Reader,job:arm::Arm<X,Q,Replies>,z:alloc::Allocate)
    requires supported::<P,L,U,A,S,C,X,Q>(a,b,o,side,d,job,z),
    ensures arm::certified::<P,X,Q,Replies>(a,b,job,observer(o,codec::application(),d),tally(o,side).1,prob::weight(side.law)),
{
    let e=observer(o,codec::application(),d);let rows=released(o,side,side.law);
    projection(o,side,d,side.law);alloc::certify::<P,X,Q,Replies>(a,b,rows,z,job,e);
    let f=|z:(S,Seq<C>)|rec::score(side.world,side.charge,o.step,o.env,o.host,o.test,o.ledger,z);
    let h=|z:(S,Seq<C>)|rec::score(side.world,side.charge,o.step,o.env,o.host,o.test,o.ledger,z).1;
    assert((|z:(S,Seq<C>)|f(z).1) =~= h);
    assert(tally(o,side).1==prob::expectation(side.law,h));
    assert(alloc::ballots(rows,e.test)==tally(o,side).1);
}
pub proof fn comparison<P:noise::Primitives,L,U,A,S,C,T,K,X,Q,Y,J>(a:Population,b:Population,g:nested::Program,
    o:Observer<L,U,A>,physical:Side<S,C,U,A>,ideal:Side<T,K,U,A>,d:Reader,left:arm::Arm<X,Q,Replies>,right:arm::Arm<Y,J,Replies>,lz:alloc::Allocate,rz:alloc::Allocate)
    requires ({
        let e=observer(o,codec::application(),d);let m=prob::weight(physical.law);let n=prob::weight(ideal.law);
        &&& m>0 && n>0 && arm::base(a,b)>0
        &&& nested::legal(g) && g.mac==v3_packet::second_mix::mac::<P>() && !left.start.arm && right.start.arm
        &&& supported::<P,L,U,A,S,C,X,Q>(a,b,o,physical,d,left,lz)
        &&& supported::<P,L,U,A,T,K,Y,J>(a,b,o,ideal,d,right,rz)
    }),
    ensures ({
        let e=observer(o,codec::application(),d);let m=prob::weight(physical.law);let n=prob::weight(ideal.law);
        let x=tally(o,physical);let y=tally(o,ideal);let den=wire::units(a,b);
        &&& den*t::dist(x.0*n,y.0*m)<=wire::charge::<P,X,Q,Y,J,Replies>(a,b,left,right,g,e,m,n)+den*(n*x.2+m*y.2)
    }),
{
    hide(tally);hide(wire::units);hide(wire::charge);hide(prob::weight);hide(observer);hide(codec::application);
    let x=tally(o,physical);let y=tally(o,ideal);let m=prob::weight(physical.law);let n=prob::weight(ideal.law);
    let e=observer(o,codec::application(),d);let gap=t::dist(x.1*n,y.1*m);let den=wire::units(a,b);
    let cost=wire::charge::<P,X,Q,Y,J,Replies>(a,b,left,right,g,e,m,n);
    certify::<P,L,U,A,S,C,X,Q>(a,b,o,physical,d,left,lz);certify::<P,L,U,A,T,K,Y,J>(a,b,o,ideal,d,right,rz);
    wire::two::<P,X,Q,Y,J,Replies>(a,b,left,right,g,e,x.1,m,y.1,n);
    assert(tally(o,physical)==rec::totals(physical.world,physical.charge,o.step,o.env,o.host,o.test,o.ledger,physical.law) &&
        tally(o,ideal)==rec::totals(ideal.world,ideal.charge,o.step,o.env,o.host,o.test,o.ledger,ideal.law)) by {reveal(tally);}
    rec::compare(physical.world,ideal.world,physical.charge,ideal.charge,o.step,o.env,o.host,o.test,o.ledger,physical.law,ideal.law,gap);
    assert(n*x.2==x.2*n && m*y.2==y.2*m) by(nonlinear_arith);
    let fail=n*x.2+m*y.2;
    assert(den*t::dist(x.0*n,y.0*m)<=cost+den*fail) by(nonlinear_arith)
        requires t::dist(x.0*n,y.0*m)<=gap+fail,den*gap<=cost;
}
pub proof fn hardware<P:noise::Primitives,L,U,A,S,C,T,K,X,Q,Y,J>(a:Population,b:Population,g:nested::Program,
    o:Observer<L,U,A>,physical:Side<S,C,U,A>,ideal:Side<T,K,U,A>,d:Reader,left:arm::Arm<X,Q,Replies>,right:arm::Arm<Y,J,Replies>,
    lz:alloc::Allocate,rz:alloc::Allocate,price:rec::joined_counts::PublicPrice<L,A,Tag>,lw:rec::joined_counts::Witness<S,U,A,C>,rw:rec::joined_counts::Witness<T,U,A,K>)
    requires ({
        &&& o.step==rec::joined_counts::accountant(price)
        &&& prob::weight(physical.law)>0 && prob::weight(ideal.law)>0 && arm::base(a,b)>0
        &&& nested::legal(g) && g.mac==v3_packet::second_mix::mac::<P>() && !left.start.arm && right.start.arm
        &&& supported::<P,L,U,A,S,C,X,Q>(a,b,o,physical,d,left,lz)
        &&& supported::<P,L,U,A,T,K,Y,J>(a,b,o,ideal,d,right,rz)
    }),
    ensures ({
        let e=observer(o,codec::application(),d);let m=prob::weight(physical.law);let n=prob::weight(ideal.law);
        let x=tally(o,physical);let y=tally(o,ideal);let den=wire::units(a,b);
        let l=rec::joined_counts::missing(physical.world,physical.charge,lw,price,o.env,o.host,o.ledger,physical.law);
        let r=rec::joined_counts::missing(ideal.world,ideal.charge,rw,price,o.env,o.host,o.ledger,ideal.law);
        &&& den*t::dist(x.0*n,y.0*m)<=wire::charge::<P,X,Q,Y,J,Replies>(a,b,left,right,g,e,m,n)+den*(n*l+m*r)
    }),
{
    hide(wire::units);hide(wire::charge);hide(rec::joined_counts::missing);hide(prob::weight);
    comparison::<P,L,U,A,S,C,T,K,X,Q,Y,J>(a,b,g,o,physical,ideal,d,left,right,lz,rz);
    rec::joined_counts::uncovered(physical.world,physical.charge,lw,price,o.env,o.host,o.test,o.ledger,physical.law);
    rec::joined_counts::uncovered(ideal.world,ideal.charge,rw,price,o.env,o.host,o.test,o.ledger,ideal.law);
    let l=rec::joined_counts::missing(physical.world,physical.charge,lw,price,o.env,o.host,o.ledger,physical.law);
    let r=rec::joined_counts::missing(ideal.world,ideal.charge,rw,price,o.env,o.host,o.ledger,ideal.law);
    let x=tally(o,physical);let y=tally(o,ideal);let den=wire::units(a,b);let n=prob::weight(ideal.law);let m=prob::weight(physical.law);
    assert(den*(n*x.2+m*y.2)<=den*(n*l+m*r)) by(nonlinear_arith) requires x.2<=l,y.2<=r;
}
}
