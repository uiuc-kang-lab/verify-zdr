use vstd::prelude::*;
use crate::{fork_mass as f,fork_source::{self as src,Seen},nitro_client::{Authority,Initiator}};

verus! {
pub struct Row { pub ticket_id:nat, pub outcome:Option<Seen>, pub weight:nat }
pub struct Prefix {
    pub inventory:Seq<Seq<u8>>, pub rows:Seq<Row>, pub weight:nat,
}
pub open spec fn draws(rows:Seq<Row>,inventory:Seq<Seq<u8>>)->f::Rows decreases rows.len() {
    if rows.len()==0 {Seq::empty()} else {
        let r=rows.last();draws(rows.drop_last(),inventory).push(src::ticket(r.outcome,inventory,r.weight))
    }
}
pub open spec fn size(rows:Seq<Row>)->nat decreases rows.len() {
    if rows.len()==0 {0} else {size(rows.drop_last())+rows.last().weight}
}
pub open spec fn approved(x:Option<Seen>)->bool { x.is_some() && x.unwrap().report.is_some() }
pub open spec fn hit(rows:Seq<Row>)->nat decreases rows.len() {
    if rows.len()==0 {0} else {let x=rows.last();
        hit(rows.drop_last())+if approved(x.outcome){x.weight}else{0}}
}
pub open spec fn outside(rows:Seq<Row>,inventory:Seq<Seq<u8>>)->nat decreases rows.len() {
    if rows.len()==0 {0} else {let x=rows.last();
        outside(rows.drop_last(),inventory)+
            if approved(x.outcome) && !inventory.contains(x.outcome.unwrap().report.unwrap().message@){x.weight}else{0}}
}
pub open spec fn forest(p:Seq<Prefix>)->f::Forest decreases p.len() {
    if p.len()==0 {Seq::empty()} else {let h=p.last();forest(p.drop_last()).push(
        f::Branch{prefix_weight:h.weight,continuations:draws(h.rows,h.inventory)})}
}
pub open spec fn votes(p:Seq<Prefix>)->nat decreases p.len() {
    if p.len()==0 {0} else {let h=p.last();votes(p.drop_last())+h.weight*hit(h.rows)}
}
pub open spec fn residual(p:Seq<Prefix>)->nat decreases p.len() {
    if p.len()==0 {0} else {let h=p.last();residual(p.drop_last())+h.weight*outside(h.rows,h.inventory)}
}

proof fn partition(rows:Seq<Row>,inventory:Seq<Seq<u8>>,m:nat)
    requires inventory.len()<=m,
    ensures hit(rows)==f::covered(draws(rows,inventory),m)+outside(rows,inventory),
    decreases rows.len(),
{
    if rows.len()>0 {
        let prev=rows.drop_last();let x=rows.last();let t=src::ticket(x.outcome,inventory,x.weight);
        partition(prev,inventory,m);
        f::add_ticket(draws(prev,inventory),t,m);
        if approved(x.outcome) && inventory.contains(x.outcome.unwrap().report.unwrap().message@){
            let msg=x.outcome.unwrap().report.unwrap().message@;
            src::slot_range(msg,inventory);
            assert(t.slot==src::slot(msg,inventory));
        }
    } else {empty_slots(draws(rows,inventory),m);}
}
proof fn empty_slots(r:f::Rows,m:nat)
    requires r.len()==0, ensures f::covered(r,m)==0, decreases m,
{ if m>0 {empty_slots(r,(m-1) as nat);} }

pub open spec fn admitted<A:Authority,N:Initiator>(p:Seq<Prefix>,m:nat,d:nat,cap:nat)->bool {
    forall|i:int| 0<=i<p.len() && (#[trigger]p[i]).weight>0 ==> {
        let h=p[i];
        &&& h.inventory.len()<=m && size(h.rows)==d
        &&& f::concentrated(draws(h.rows,h.inventory),cap)
        &&& forall|j:int|0<=j<h.rows.len() && (#[trigger]h.rows[j]).outcome.is_some() ==>
                 h.rows[j].outcome.unwrap().sound::<A,N>()
    }
}
proof fn link<A:Authority,N:Initiator>(p:Seq<Prefix>,m:nat,d:nat,cap:nat)
    requires admitted::<A,N>(p,m,d,cap),
    ensures votes(p)==f::credited(forest(p),m)+residual(p),
        f::spread(forest(p),cap),
    decreases p.len(),
{
    if p.len()>0 {
        let old=p.drop_last();let h=p.last();let branches=forest(p);let prior=forest(old);
        assert(forall|i:int|0<=i<old.len() ==> #[trigger]old[i]==p[i]);link::<A,N>(old,m,d,cap);
        assert(branches.drop_last() =~= prior);
        if h.weight>0 {
            assert(h.inventory.len()<=m && f::concentrated(draws(h.rows,h.inventory),cap));
            partition(h.rows,h.inventory,m);
        }
        let a=hit(h.rows);let k=f::covered(draws(h.rows,h.inventory),m);let u=outside(h.rows,h.inventory);let w=h.weight;
        assert(w*a==w*k+w*u) by(nonlinear_arith) requires w==0 || a==k+u;
        assert forall|i:int|0<=i<branches.len() && (#[trigger]branches[i]).prefix_weight>0
            implies f::concentrated(branches[i].continuations,cap) by {
            if i<prior.len(){assert(branches[i]==prior[i]);}else{assert(branches[i]==branches.last());}
        }
    }
}

// Sufficient strict certificate for any individual uniform candidate satisfying
// the premises. The same witness threshold and caps may be used for an entire
// class. Probabilities are denominated explicitly in *different* single and
// ordered-pair populations W*D and W*D^2. No division or square root is needed.
pub proof fn exclude<A:Authority,N:Initiator>(p:Seq<Prefix>,m:nat,d:nat,cap:nat,
    out_cap:nat,pair_cap:nat,k:nat,real_yes:nat,real_total:nat,eps_num:nat,eps_den:nat)
    requires
        admitted::<A,N>(p,m,d,cap),0<d,0<real_total,0<eps_den,0<f::outer(forest(p)),
        residual(p)<=out_cap, f::alarms(forest(p),m)<=pair_cap,
        k*k>f::outer(forest(p))*m*(cap*k+pair_cap),
        (out_cap+k)*real_total*eps_den+eps_num*real_total*(f::outer(forest(p))*d)
            <=real_yes*(f::outer(forest(p))*d)*eps_den,
    ensures real_yes*(f::outer(forest(p))*d)*eps_den >
        votes(p)*real_total*eps_den+eps_num*real_total*(f::outer(forest(p))*d),
{
    link::<A,N>(p,m,d,cap);let a=forest(p);f::joint(a,m,cap);
    let paid=f::credited(a,m);let w=f::outer(a);let loss=f::alarms(a,m);
    smaller(paid,k,w*m,cap,loss,pair_cap);
    assert(votes(p)<out_cap+k);
    let v=votes(p);let limit=out_cap+k;
    assert(v*real_total*eps_den<limit*real_total*eps_den) by(nonlinear_arith)
        requires v<limit,real_total>0,eps_den>0;
}

proof fn smaller(p:nat,k:nat,l:nat,c:nat,e:nat,limit:nat)
    requires e<=limit,p*p<=l*(c*p+e),k*k>l*(c*k+limit),
    ensures p<k,
{
    if p>=k {
        assert(k>l*c) by(nonlinear_arith) requires k*k>l*(c*k+limit);
        assert(p*p-k*k==(p-k)*(p+k)) by(nonlinear_arith);
        assert((p-k)*(l*c)<=(p-k)*(p+k)) by(nonlinear_arith) requires p>=k,k>l*c;
        assert(p*p-l*(c*p+e)>=k*k-l*(c*k+limit)) by(nonlinear_arith)
            requires e<=limit,p*p-k*k==(p-k)*(p+k),(p-k)*(l*c)<=(p-k)*(p+k);
    }
}
}
