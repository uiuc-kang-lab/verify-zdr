use vstd::prelude::*;
use certificate_base::packet_math::{Term,eval,product};
use certificate_base::checked_packet_expression::{reported,selected,terms};

verus! {
pub struct Row {
    pub original:nat,
    pub ideal:nat,
    pub advantage:nat,
    pub certified:Option<nat>,
}

pub open spec fn clip(x:nat,den:nat)->nat { if x<den {x} else {den} }
pub open spec fn base(r:Row,den:nat)->nat { clip(r.ideal+r.certified.unwrap_or(0),den) }
pub open spec fn unpaid(r:Row)->nat { if r.certified.is_some() {0} else {r.advantage} }
pub open spec fn justified(r:Row,den:nat)->bool {
    r.original<=den && r.original<=r.ideal+r.advantage &&
        (r.certified.is_some() ==> r.advantage<=r.certified.unwrap())
}
pub proof fn single(r:Row,den:nat)
    requires justified(r,den),
    ensures r.original<=base(r,den)+unpaid(r) {
    match r.certified {Some(_)=>{},None=>{}}
}

pub open spec fn originals(rows:Seq<Row>)->Seq<nat> {rows.map(|_:int,r:Row|r.original)}
pub open spec fn paid(rows:Seq<Row>,den:nat)->Seq<nat> {rows.map(|_:int,r:Row|base(r,den))}
pub open spec fn missing(rows:Seq<Row>)->Seq<nat> {rows.map(|_:int,r:Row|unpaid(r))}
pub open spec fn admissible(ts:Seq<Term>,rows:Seq<Row>,den:nat)->bool {
    (forall|i:int| 0<=i<ts.len() ==> #[trigger] ts[i].leaf<rows.len())
      && (forall|i:int| 0<=i<rows.len() ==> #[trigger] justified(rows[i],den))
}
pub proof fn combine(ts:Seq<Term>,q:Seq<nat>,rows:Seq<Row>,den:nat)
    requires admissible(ts,rows,den),
    ensures eval(ts,q,originals(rows))<=eval(ts,q,paid(rows,den))+eval(ts,q,missing(rows)),
    decreases ts.len() {
    if ts.len()>0 {
        let prior=ts.drop_last();
        assert forall|i:int| 0<=i<prior.len() implies #[trigger] prior[i].leaf<rows.len() by {assert(prior[i]==ts[i]);}
        combine(prior,q,rows,den);
        let t=ts.last(); let i=t.leaf as int;
        assert(t==ts[ts.len()-1]); single(rows[i],den);
        let w=t.coefficient*product(t.powers,q);
        let a=originals(rows)[i];let b=paid(rows,den)[i];let m=missing(rows)[i];
        assert(w*a<=w*b+w*m) by(nonlinear_arith) requires a<=b+m;
    }
}

// Connect missing leaf-wise advantages to exactly the original signed polynomial.
// Clip each covered primitive probability independently before summing the 45 terms.
pub proof fn selected_residual(q:Seq<nat>,rows:Seq<Row>,den:nat)
    requires q.len()==10,rows.len()==38,den>0,
        forall|i:int| 0<=i<38 ==> #[trigger] justified(rows[i],den),
    ensures reported(q,originals(rows))<=reported(q,paid(rows,den))+reported(q,missing(rows)) {
    selected(q,originals(rows));selected(q,paid(rows,den));selected(q,missing(rows));
    combine(terms(),q,rows,den);
}

pub proof fn original_policy(q:Seq<nat>,rows:Seq<Row>,den:nat,source:nat,guarded:nat,left:nat,right:nat)
    requires q.len()==10,rows.len()==38,den>0,source<=den,
        forall|i:int| 0<=i<38 ==> #[trigger] justified(rows[i],den),
        source<=guarded+left+right,guarded<=reported(q,originals(rows)),
    ensures source<=clip(reported(q,paid(rows,den))+reported(q,missing(rows))+left+right,den) {
    selected_residual(q,rows,den);
}
}
