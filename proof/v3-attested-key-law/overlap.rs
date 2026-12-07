//! Restrict the actual source allocation to complete physical retirement certificates.
use super::*;
use v3_packet::eligible as gate;
use rec::joined_counts as counts;
verus! {
pub type Witnesses<S,U,A,C>=spec_fn(nat)->counts::Witness<S,U,A,C>;
pub open spec fn observed<L,U,A,S,C>(o:Observer<L,U,A>,s:Side<S,C,U,A>,z:(S,Seq<C>))->History {
    j::run(rec::physical_world(s.world,s.charge),o.env,o.host,(z.0,o.ledger.work),seq![],z.1)
}
pub open spec fn rows<L,U,A,S,C>(o:Observer<L,U,A>,s:Side<S,C,U,A>,law:prob::Law<(S,Seq<C>)>)->alloc::Law<History> {
    Seq::new(law.len(),|i:int|(observed(o,s,law[i].0),law[i].1))
}
pub open spec fn checked<L,U,A,S,C>(o:Observer<L,U,A>,s:Side<S,C,U,A>,p:counts::PublicPrice<L,A,Tag>,
    w:Witnesses<S,U,A,C>)->gate::Keep {
    |i:nat|{let z=s.law[i as int].0;counts::checked(s.world,s.charge,w(i),p,o.env,o.host,z.0,o.ledger,seq![],z.1)}
}
pub open spec fn paid<L,U,A,S,C,X,Q>(a:Population,b:Population,o:Observer<L,U,A>,s:Side<S,C,U,A>,job:arm::Arm<X,Q,Replies>,
    z:alloc::Allocate,p:counts::PublicPrice<L,A,Tag>,w:Witnesses<S,U,A,C>)->arm::Arm<X,Q,Replies> {
    let admitted=gate::select(z,checked(o,s,p,w));let actual=rows(o,s,s.law);
    arm::Arm{start:job.start,render:job.render,known:alloc::col(s.law.len(),admitted),other:alloc::extra(a,b,actual,admitted,o.test)}
}
pub open spec fn candidate<P:noise::Primitives,L,U,A,S,C,X,Q>(a:Population,b:Population,o:Observer<L,U,A>,s:Side<S,C,U,A>,
    job:arm::Arm<X,Q,Replies>,z:alloc::Allocate)->bool {
    let initial=released(o,s,s.law);let credits=alloc::col(s.law.len(),z);
    &&& issuer::admitted::<P,X,Q>(a,b,job.start)
    &&& alloc::good(a,b,initial,z,|i:nat,j:nat|arm::stopped::<P,X,Q,Replies>(a,b,job,i,j,true))
    &&& forall|i:nat,j:nat|i<bank::size(a) && j<bank::size(b) ==>
        #[trigger] credits(i,j)<=mass::copies(mass::mass(a,b),prob::weight(s.law))(i,j)
}
pub proof fn uncovered<P:noise::Primitives,L,U,A,S,C,X,Q>(a:Population,b:Population,o:Observer<L,U,A>,s:Side<S,C,U,A>,
    job:arm::Arm<X,Q,Replies>,z:alloc::Allocate,p:counts::PublicPrice<L,A,Tag>,w:Witnesses<S,U,A,C>)
    requires candidate::<P,L,U,A,S,C,X,Q>(a,b,o,s,job,z),
    ensures ({
        let n=s.law.len();let full=mass::total(a,b,mass::copies(mass::mass(a,b),prob::weight(s.law)));
        let initial=mass::total(a,b,alloc::col(n,z));let keep=checked(o,s,p,w);
        let retained=mass::total(a,b,paid(a,b,o,s,job,z,p,w).known);
        let removed=mass::total(a,b,alloc::col(n,gate::excluded(z,keep)));
        &&& full>=initial && initial==retained+removed
        &&& (full-retained) as nat==(full-initial) as nat+removed
    }),
{
    let n=s.law.len();let full=mass::copies(mass::mass(a,b),prob::weight(s.law));let keep=checked(o,s,p,w);
    gate::bounded(a,b,alloc::col(n,z),full);gate::partition(a,b,z,keep,n);gate::complement(a,b,z,keep,n,mass::total(a,b,full));
}
proof fn votes<L,U,A,S,C>(o:Observer<L,U,A>,s:Side<S,C,U,A>,law:prob::Law<(S,Seq<C>)>)
    ensures ({
        let r=rows(o,s,law);let score=|z:(S,Seq<C>)|rec::score(s.world,s.charge,o.step,o.env,o.host,o.test,o.ledger,z).0;
        &&& alloc::units(r)==prob::weight(law) && alloc::ballots(r,o.test)==prob::expectation(law,score)
    }),decreases law.len(),
{
    hide(j::run);reveal_with_fuel(prob::expectation,2);
    let r=rows(o,s,law);if law.len()>0{
        let z=law.last().0;let w=law.last().1;votes(o,s,law.drop_last());
        assert(r.drop_last() =~= rows(o,s,law.drop_last()));assert(r.last()==(observed(o,s,z),w));
        let f=|z:(S,Seq<C>)|rec::score(s.world,s.charge,o.step,o.env,o.host,o.test,o.ledger,z).0;
        assert(prob::expectation(law,f)==prob::expectation(law.drop_last(),f)+w*f(z));
    }
}
proof fn history<L,U,A,S,C>(o:Observer<L,U,A>,s:Side<S,C,U,A>,p:counts::PublicPrice<L,A,Tag>,w:Witnesses<S,U,A,C>,i:nat)
    requires o.step==counts::accountant(p),i<s.law.len(),checked(o,s,p,w)(i),
    ensures ({
        let z=s.law[i as int].0;let r=released(o,s,s.law);
        &&& observed(o,s,z)==converted(o.step,o.ledger,o.host,codec::decode(r[i as int].0))
    }),
{
    hide(j::run);hide(codec::encode);hide(codec::decode);hide(converted);
    let z=s.law[i as int].0;let empty:History=seq![];
    counts::application(s.world,s.charge,w(i),p,o.env,o.host,z.0,o.ledger,empty,z.1);
    online(rec::protocol(s.world),o.step,o.ledger,o.host,o.env,z.0,empty,z.1);
    assert(converted(o.step,o.ledger,o.host,empty) =~= empty) by {reveal(converted);}
    codec::protocol_rows(s.world,pull_env(o.step,o.ledger,o.host,o.env),pull_host(o.step,o.ledger,o.host),z.0,empty,z.1);
    codec::inverse(raw(o,s,z));
}
pub proof fn certify_joint<P:noise::Primitives,L,U,A,S,C,X,Q>(a:Population,b:Population,o:Observer<L,U,A>,s:Side<S,C,U,A>,d:Reader,
    job:arm::Arm<X,Q,Replies>,z:alloc::Allocate,p:counts::PublicPrice<L,A,Tag>,w:Witnesses<S,U,A,C>)
    requires o.step==counts::accountant(p),candidate::<P,L,U,A,S,C,X,Q>(a,b,o,s,job,z),
    ensures ({
        let final_job=paid(a,b,o,s,job,z,p,w);let e=observer(o,codec::application(),d);
        &&& arm::certified::<P,X,Q,Replies>(a,b,final_job,e,tally(o,s).0,prob::weight(s.law))
    }),
{
    hide(j::run);hide(arm::stopped);hide(mass::total);hide(codec::decode);hide(alloc::col);hide(converted);
    let initial=released(o,s,s.law);let actual=rows(o,s,s.law);let keep=checked(o,s,p,w);let retained=gate::select(z,keep);
    let m=prob::weight(s.law);let final_job=paid(a,b,o,s,job,z,p,w);
    let view=|i:nat,j:nat|arm::stopped::<P,X,Q,Replies>(a,b,job,i,j,true);
    let v=|i:nat,j:nat|converted(o.step,o.ledger,o.host,codec::decode(view(i,j)));
    assert forall|r:nat|r<actual.len() implies mass::total(a,b,#[trigger] retained(r))<=alloc::capacity(a,b)*actual[r as int].1 by {
        if keep(r){assert(mass::total(a,b,z(r))<=alloc::capacity(a,b)*initial[r as int].1);}else{alloc::empty(a,b,alloc::zero());}
    }
    assert forall|r:nat,i:nat,j:nat|r<actual.len() && i<bank::size(a) && j<bank::size(b) && #[trigger] retained(r)(i,j)>0
        implies v(i,j)==actual[r as int].0 by {
        assert(keep(r) && z(r)(i,j)>0);assert(view(i,j)==initial[r as int].0);history(o,s,p,w,r);
    }
    assert(alloc::good(a,b,actual,retained,v));alloc::audit(a,b,actual,retained,v,o.test);alloc::full(a,b,m);
    let e=observer(o,codec::application(),d);
    let scores=issuer::score::<P,X,Q>(a,b,final_job.start,arm::vote(final_job,e),true,true);
    assert(scores =~= (|i:nat,j:nat|t::vote((o.test)(v(i,j))))) by {reveal(arm::stopped);}
    assert forall|i:nat,j:nat|i<bank::size(a) && j<bank::size(b) implies
        #[trigger] (final_job.known)(i,j)<=mass::copies(mass::mass(a,b),m)(i,j) by {
        gate::columns(z,keep,s.law.len(),i,j);assert(alloc::col(s.law.len(),z)(i,j)<=mass::copies(mass::mass(a,b),m)(i,j));
    }
    votes(o,s,s.law);
    let f=|z:(S,Seq<C>)|rec::score(s.world,s.charge,o.step,o.env,o.host,o.test,o.ledger,z);
    let h=|z:(S,Seq<C>)|rec::score(s.world,s.charge,o.step,o.env,o.host,o.test,o.ledger,z).0;
    assert((|z:(S,Seq<C>)|f(z).0) =~= h);assert(tally(o,s).0==prob::expectation(s.law,h));
    assert(m*alloc::capacity(a,b)==alloc::capacity(a,b)*m) by(nonlinear_arith);
}
pub proof fn comparison<P:noise::Primitives,L,U,A,S,C,T,K,X,Q,Y,J>(a:Population,b:Population,g:nested::Program,
    o:Observer<L,U,A>,l:Side<S,C,U,A>,r:Side<T,K,U,A>,d:Reader,left:arm::Arm<X,Q,Replies>,right:arm::Arm<Y,J,Replies>,
    lz:alloc::Allocate,rz:alloc::Allocate,p:counts::PublicPrice<L,A,Tag>,lw:Witnesses<S,U,A,C>,rw:Witnesses<T,U,A,K>)
    requires o.step==counts::accountant(p),prob::weight(l.law)>0,prob::weight(r.law)>0,arm::base(a,b)>0,
        nested::legal(g),g.mac==v3_packet::second_mix::mac::<P>(),!left.start.arm,right.start.arm,
        candidate::<P,L,U,A,S,C,X,Q>(a,b,o,l,left,lz),candidate::<P,L,U,A,T,K,Y,J>(a,b,o,r,right,rz),
    ensures ({
        let e=observer(o,codec::application(),d);let m=prob::weight(l.law);let n=prob::weight(r.law);
        let x=paid(a,b,o,l,left,lz,p,lw);let y=paid(a,b,o,r,right,rz,p,rw);
        &&& wire::units(a,b)*t::dist(tally(o,l).0*n,tally(o,r).0*m)<=wire::charge::<P,X,Q,Y,J,Replies>(a,b,x,y,g,e,m,n)
    }),
{
    let e=observer(o,codec::application(),d);certify_joint::<P,L,U,A,S,C,X,Q>(a,b,o,l,d,left,lz,p,lw);
    certify_joint::<P,L,U,A,T,K,Y,J>(a,b,o,r,d,right,rz,p,rw);
    wire::two::<P,X,Q,Y,J,Replies>(a,b,paid(a,b,o,l,left,lz,p,lw),paid(a,b,o,r,right,rz,p,rw),g,e,
        tally(o,l).0,prob::weight(l.law),tally(o,r).0,prob::weight(r.law));
}
}
