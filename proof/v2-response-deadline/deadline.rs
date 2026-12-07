//! Compare completed-header votes using the two original marginal populations at commitment.
use super::{self as choice,finite::{Law,weight,expectation},Menu,Header,Ticket};
use vstd::prelude::*;
verus! {

/// V contains the entire timely decision view, including the policy state and coins.
pub struct Trial<V,A> { pub view:V, pub returned:Option<Header<A>> }
pub struct Cell<V,A> { pub view:V, pub left:Law<Trial<V,A>>,pub right:Law<Trial<V,A>> }
pub type Policy<V>=spec_fn(V)->Option<u32>;
pub open spec fn yes<V,A>(m:Menu<A>,bit:bool)->spec_fn(Trial<V,A>)->nat {
    |r:Trial<V,A>|choice::vote(Ticket{menu:m,bit,returned:r.returned})
}
pub open spec fn qualifies<A>(m:Menu<A>,bit:bool,chosen:Option<u32>)->bool {
    m.valid() && (chosen matches Some(n) && choice::prefix(n,m.cut)==choice::prefix(m.size(bit),m.cut))
}
/// A missing, stopped, partial or differently addressed read can reject regardless of the decision.
/// Every completed addressed sample must agree with the size actually committed by this policy.
pub open spec fn represented<V,A>(rows:Law<Trial<V,A>>,view:V,m:Menu<A>,p:Policy<V>)->bool {
    forall|i:int|0<=i<rows.len() && rows[i].1>0 ==> ({
        let r=(#[trigger] rows[i]).0;
        &&& r.view==view
        &&& choice::complete(r.returned,m.address,m.cut) matches Some(h)
              ==> p(view) matches Some(n) && n<=m.cap && h.bytes==choice::prefix(n,m.cut)
    })
}
proof fn arm<V,A>(d:Law<Trial<V,A>>,v:V,m:Menu<A>,bit:bool,p:Policy<V>)
    requires represented(d,v,m,p),
    ensures expectation(d,yes(m,bit))<=weight(d),
        !qualifies(m,bit,p(v)) ==> expectation(d,yes(m,bit))==0,
    decreases d.len(),
{
    if d.len()>0 {
        let tail=d.drop_last();
        assert forall|i:int|0<=i<tail.len() implies #[trigger] tail[i]==d[i] by {}
        arm(tail,v,m,bit,p);
        let (row,w)=d.last();
        let t=Ticket{menu:m,bit,returned:row.returned};
        choice::project_vote(t);
        if w>0 {
            assert(d[d.len()-1]==(row,w));
            assert(row.view==v);
            if yes(m,bit)(row)==1 {
                assert(choice::complete(row.returned,m.address,m.cut).is_some());
                assert(qualifies(m,bit,p(v)));
            }
        }
        assert(w*yes(m,bit)(row)<=w) by(nonlinear_arith) requires yes(m,bit)(row)<=1;
    }
}

pub open spec fn minimum(x:nat,y:nat)->nat {if x<y{x}else{y}}
pub open spec fn votes<V,A>(cells:Seq<Cell<V,A>>,m:Menu<A>,bit:bool)->nat decreases cells.len() {
    if cells.len()==0 {0} else {
        let c=cells.last();
        votes(cells.drop_last(),m,bit)+expectation(if bit{c.right}else{c.left},yes(m,bit))
    }
}
pub open spec fn mass<V,A>(cells:Seq<Cell<V,A>>,bit:bool)->nat decreases cells.len() {
    if cells.len()==0 {0} else {
        let c=cells.last();mass(cells.drop_last(),bit)+weight(if bit{c.right}else{c.left})
    }
}
pub open spec fn overlap<V,A>(cells:Seq<Cell<V,A>>)->nat decreases cells.len() {
    if cells.len()==0 {0} else {
        let c=cells.last();overlap(cells.drop_last())+minimum(weight(c.left),weight(c.right))
    }
}
pub open spec fn covered<V,A>(cells:Seq<Cell<V,A>>,m:Menu<A>,p:Policy<V>)->bool {
    forall|i:int|0<=i<cells.len() ==> {
        let c=#[trigger] cells[i];represented(c.left,c.view,m,p) && represented(c.right,c.view,m,p)
    }
}

/// Adding the overlap to the accepted weight never exceeds the two original arm masses.
pub proof fn ceiling<V,A>(cells:Seq<Cell<V,A>>,m:Menu<A>,p:Policy<V>)
    requires covered(cells,m,p),
    ensures votes(cells,m,false)+votes(cells,m,true)+overlap(cells)<=mass(cells,false)+mass(cells,true),
    decreases cells.len(),
{
    if cells.len()>0 {
        let tail=cells.drop_last();
        assert forall|i:int|0<=i<tail.len() implies #[trigger] tail[i]==cells[i] by {}
        ceiling(tail,m,p);
        let c=cells.last();assert(cells[cells.len()-1]==c);
        arm(c.left,c.view,m,false,p);arm(c.right,c.view,m,true,p);
        assert(!(qualifies(m,false,p(c.view)) && qualifies(m,true,p(c.view))));
    }
}

pub proof fn equal_weight_gap<V,A>(cells:Seq<Cell<V,A>>,m:Menu<A>,p:Policy<V>,w:nat)
    requires covered(cells,m,p),w>0,mass(cells,false)==w,mass(cells,true)==w,
    ensures votes(cells,m,false)+votes(cells,m,true)+overlap(cells)<=2*w,
{ ceiling(cells,m,p); }

/// Splitting a coarse cell by any other lawful field cannot increase overlap.
/// In particular both observed arms can have the same projection and disjoint refinements.
pub proof fn refine(left0:nat,right0:nat,left1:nat,right1:nat)
    ensures minimum(left0,right0)+minimum(left1,right1)<=minimum(left0+left1,right0+right1),
{}
pub proof fn unknown_field(w:nat)
    ensures minimum(w,w)==w, minimum(w,0)+minimum(0,w)==0,
{}

pub open spec fn population<V,A>(cells:Seq<Cell<V,A>>,bit:bool)->Law<Trial<V,A>>
    decreases cells.len(),
{
    if cells.len()==0 {Seq::empty()} else {
        let c=cells.last();
        population(cells.drop_last(),bit)+(if bit{c.right}else{c.left})
    }
}
proof fn sum_laws<X>(a:Law<X>,b:Law<X>,f:spec_fn(X)->nat)
    ensures weight(a+b)==weight(a)+weight(b),
        expectation(a+b,f)==expectation(a,f)+expectation(b,f),
    decreases b.len(),
{
    if b.len()>0 {
        sum_laws(a,b.drop_last(),f);
        assert((a+b).drop_last() =~= a+b.drop_last());
    }else{assert(a+b =~= a);}
}
pub proof fn original_score<V,A>(c:Seq<Cell<V,A>>,m:Menu<A>,bit:bool)
    ensures weight(population(c,bit))==mass(c,bit),
        expectation(population(c,bit),yes(m,bit))==votes(c,m,bit),
    decreases c.len(),
{
    if c.len()>0 {
        original_score(c.drop_last(),m,bit);
        sum_laws(population(c.drop_last(),bit),if bit{c.last().right}else{c.last().left},yes(m,bit));
    }
}

/// On the confirmed hello/Paris source law, the signed four-byte ballot gap from
/// the two actual fair ideal arms is at least O/(2W). Exact marginals up to row
/// ordering/splitting are allowed through equality of normalized finite laws.
pub proof fn measured_gap<V>(c:Seq<Cell<V,usize>>,p:Policy<V>,actual0:Law<Trial<V,usize>>,actual1:Law<Trial<V,usize>>,w:nat)
    requires covered(c,super::matched::menu(),p),w>0,mass(c,false)==w,mass(c,true)==w,
        weight(actual0)==w, weight(actual1)==w,
        choice::same_distribution(actual0,population(c,false)), choice::same_distribution(actual1,population(c,true)),
    ensures ({
        let m=super::matched::menu();let source=super::matched::population();
        let z=expectation(actual0,yes(m,false))+expectation(actual1,yes(m,true));
        choice::real_yes(source)*(2*w)>=weight(source)*(z+overlap(c))
    }),
{
    let m=super::matched::menu();
    super::matched::measured();
    equal_weight_gap(c,m,p,w);original_score(c,m,false);original_score(c,m,true);
    assert(expectation(actual0,yes(m,false))*w==votes(c,m,false)*w);
    assert(expectation(actual1,yes(m,true))*w==votes(c,m,true)*w);
    assert(expectation(actual0,yes(m,false))==votes(c,m,false)) by(nonlinear_arith)
        requires expectation(actual0,yes(m,false))*w==votes(c,m,false)*w,w>0;
    assert(expectation(actual1,yes(m,true))==votes(c,m,true)) by(nonlinear_arith)
        requires expectation(actual1,yes(m,true))*w==votes(c,m,true)*w,w>0;
}

/// This binary test reads only the complete decision view and the policy's
/// own chosen size. It does not inspect the later public header or the private bit.
pub open spec fn predicts_first<V,A>(m:Menu<A>,p:Policy<V>)->spec_fn(Trial<V,A>)->nat {
    |r:Trial<V,A>| if qualifies(m,false,p(r.view)){1nat}else{0nat}
}
pub open spec fn faithful<V,A>(rows:Law<Trial<V,A>>,m:Menu<A>,p:Policy<V>)->bool {
    forall|i:int|0<=i<rows.len() && rows[i].1>0 ==> ({
        let r=(#[trigger] rows[i]).0;
        choice::complete(r.returned,m.address,m.cut) matches Some(h)
          ==> p(r.view) matches Some(n) && n<=m.cap && h.bytes==choice::prefix(n,m.cut)
    })
}
proof fn predictions<V,A>(rows:Law<Trial<V,A>>,m:Menu<A>,p:Policy<V>,bit:bool)
    requires faithful(rows,m,p),
    ensures if bit {
        expectation(rows,yes(m,bit))+expectation(rows,predicts_first(m,p))<=weight(rows)
    }else{
        expectation(rows,yes(m,bit))<=expectation(rows,predicts_first(m,p))
    },
    decreases rows.len(),
{
    if rows.len()>0 {
        let tail=rows.drop_last();
        assert forall|i:int|0<=i<tail.len() implies #[trigger] tail[i]==rows[i] by {}
        predictions(tail,m,p,bit);
        let (r,w)=rows.last();let y=yes(m,bit)(r);let q=predicts_first(m,p)(r);
        if w>0 {
            assert(rows[rows.len()-1]==(r,w));
            choice::project_vote(Ticket{menu:m,bit,returned:r.returned});
            if y==1 {
                assert(choice::complete(r.returned,m.address,m.cut).is_some());
                assert(qualifies(m,bit,p(r.view)));
            }
            if bit {
                assert(w*y+w*q<=w) by(nonlinear_arith) requires y+q<=1;
            }else{assert(w*y<=w*q) by(nonlinear_arith) requires y<=q;}
        }
    }
}

/// For any two independently supplied finite ideal marginals, successful
/// prediction of both private headers gives a test on the earlier views.
/// No normalized complete-view equality, partition or fork coupling is needed.
pub proof fn decision_test<V>(left:Law<Trial<V,usize>>,right:Law<Trial<V,usize>>,p:Policy<V>,w:nat)
    requires weight(left)==w,weight(right)==w,w>0,
        faithful(left,super::matched::menu(),p),faithful(right,super::matched::menu(),p),
    ensures ({
        let m=super::matched::menu();
        let test=predicts_first(m,p);let a=expectation(left,test);let b=expectation(right,test);
        let y=expectation(left,yes(m,false))+expectation(right,yes(m,true));
        &&& y+b<=w+a
        &&& 2*w*choice::real_yes(super::matched::population())+2*a >= 2*y+2*w+2*b
    }),
{
    let m=super::matched::menu();
    predictions(left,m,p,false);predictions(right,m,p,true);
    super::matched::measured();
}
}
