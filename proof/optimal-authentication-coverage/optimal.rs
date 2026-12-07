// This child module extends the byte-identical two-law transport article.
use super::*;

verus! {
pub type Mask = spec_fn(int)->bool;

pub open spec fn useful(n:Native)->bool {
    n.selected && !local(n)
}

pub open spec fn credit_at(ns:Seq<Native>,gs:Seq<Game>,f:Flow,i:int)->nat {
    if useful(ns[i]) {row(gs.len(),f,i)} else {0}
}

pub open spec fn credit(ns:Seq<Native>,gs:Seq<Game>,f:Flow)->nat {
    sum(ns.len(),|i:int|credit_at(ns,gs,f,i))
}

pub open spec fn covers(ns:Seq<Native>,gs:Seq<Game>,left:Mask,right:Mask)->bool {
    forall|i:int,j:int| 0<=i<ns.len() && 0<=j<gs.len()
        && useful(ns[i]) && #[trigger] represented(ns[i],gs[j]) ==> left(i) || right(j)
}

pub open spec fn price(ns:Seq<Native>,gs:Seq<Game>,left:Mask,right:Mask)->nat {
    sum(ns.len(),|i:int|if left(i) {ns[i].weight*game_total(gs)} else {0nat})
        + sum(gs.len(),|j:int|if right(j) {gs[j].weight*native_total(ns)} else {0nat})
}

pub proof fn account(ns:Seq<Native>,gs:Seq<Game>,f:Flow)
    requires admissible(ns,gs,f),
    ensures credit(ns,gs,f) + residual(ns,gs,f)
        == sum(ns.len(),|i:int|selected(ns[i])) * game_total(gs),
{
    let b=game_total(gs);let n=ns.len();let m=gs.len();
    let gain=|i:int|credit_at(ns,gs,f,i);
    let lost=|i:int|unmatched(ns,gs,f,i);
    let other=|i:int|other_charge(ns,gs,f,i);
    let value=|i:int|selected(ns[i]);
    assert forall|i:int| 0<=i<n implies
        #[trigger] gain(i)+lost(i)+other(i)==value(i)*b by {
        let w=ns[i].weight;
        let amount=row(m,f,i);
        assert(amount<=w*b);
        if ns[i].selected {
            assert(value(i)==w);
            assert(lost(i)+amount==w*b);
            if local(ns[i]) {assert(gain(i)==0 && other(i)==amount);}
            else {assert(gain(i)==amount && other(i)==0);}
        } else {
            assert(value(i)==0 && gain(i)==0 && lost(i)==0 && other(i)==0);
        }
    }
    add(n,gain,lost); add(n,|i:int|gain(i)+lost(i),other);
    equal(n,|i:int|gain(i)+lost(i)+other(i),|i:int|value(i)*b);
    let together=|i:int|(gain(i)+lost(i))+other(i);
    let joined=|i:int|gain(i)+lost(i);
    assert(together =~= (|i:int|joined(i)+other(i)));
    assert((|i:int|selected(ns[i])) =~= value);
    scale(n,value,b);
}

/// Each unit of useful credit encounters at least one chosen endpoint. Charge
/// a covered row first and the other rows to the covered columns.
pub proof fn weak_duality(ns:Seq<Native>,gs:Seq<Game>,f:Flow,left:Mask,right:Mask)
    requires admissible(ns,gs,f),covers(ns,gs,left,right),
    ensures credit(ns,gs,f)<=price(ns,gs,left,right),
{
    let n=ns.len();let m=gs.len();let a=native_total(ns);let b=game_total(gs);
    let own=|i:int|if left(i) {credit_at(ns,gs,f,i)} else {0nat};
    let rest:Flow=|i:int,j:int|if !left(i) && useful(ns[i]) {f(i,j)} else {0nat};
    let leftcap=|i:int|if left(i) {ns[i].weight*b} else {0nat};
    let rightcap=|j:int|if right(j) {gs[j].weight*a} else {0nat};
    let rows=|i:int|row(m,rest,i);
    let cols=|j:int|col(n,rest,j);
    assert forall|i:int| 0<=i<n implies #[trigger] own(i)<=leftcap(i) by {
        assert(row(m,f,i)<=ns[i].weight*b);
    }
    assert forall|i:int| 0<=i<n implies #[trigger] credit_at(ns,gs,f,i)==own(i)+rows(i) by {
        if !left(i) && useful(ns[i]) {
            equal(m,|j:int|rest(i,j),|j:int|f(i,j));
        } else {
            equal(m,|j:int|rest(i,j),|_:int|0nat);zero(m);
        }
    }
    assert forall|j:int| 0<=j<m implies #[trigger] cols(j)<=rightcap(j) by {
        if right(j) {
            less(n,|i:int|rest(i,j),|i:int|f(i,j));assert(col(n,f,j)<=gs[j].weight*a);
        } else {
            assert forall|i:int| 0<=i<n implies #[trigger] rest(i,j)==0 by {
                if !left(i) && useful(ns[i]) && f(i,j)>0 {
                    assert(represented(ns[i],gs[j]));assert(left(i)||right(j));
                }
            }
            equal(n,|i:int|rest(i,j),|_:int|0nat);zero(n);
        }
    }
    less(n,own,leftcap);less(m,cols,rightcap);transpose(n,m,rest);
    equal(n,|i:int|credit_at(ns,gs,f,i),|i:int|own(i)+rows(i));add(n,own,rows);
}

pub proof fn optimal(ns:Seq<Native>,gs:Seq<Game>,chosen:Flow,alternative:Flow,left:Mask,right:Mask)
    requires admissible(ns,gs,chosen), admissible(ns,gs,alternative), covers(ns,gs,left,right),
        credit(ns,gs,chosen)==price(ns,gs,left,right),
    ensures residual(ns,gs,chosen)<=residual(ns,gs,alternative),
        credit(ns,gs,alternative)<=credit(ns,gs,chosen),
{
    weak_duality(ns,gs,alternative,left,right);
    account(ns,gs,chosen);account(ns,gs,alternative);
}

/// The common unconditioned game contribution is fixed while the association
/// varies. Integer ticket rounding and clipping preserve the minimizer.
pub proof fn tickets(ns:Seq<Native>,gs:Seq<Game>,chosen:Flow,alternative:Flow,
    left:Mask,right:Mask,game_charge:nat)
    requires game_total(gs)>0,admissible(ns,gs,chosen),admissible(ns,gs,alternative),
        covers(ns,gs,left,right),credit(ns,gs,chosen)==price(ns,gs,left,right),
    ensures ({
        let b=game_total(gs);let v=sum(ns.len(),|i:int|selected(ns[i]));
        limited(v,residual(ns,gs,chosen)+game_charge,b)
            <=limited(v,residual(ns,gs,alternative)+game_charge,b)
    }),
{
    optimal(ns,gs,chosen,alternative,left,right);
    let b=game_total(gs);
    let x=residual(ns,gs,chosen)+game_charge;
    let y=residual(ns,gs,alternative)+game_charge;
    vstd::arithmetic::div_mod::lemma_div_is_ordered(x as int,y as int,b as int);
}


/// Instantiate the predecessor's two directional caps under its original
/// source and game premises, and compare the resulting ticket bound itself.
pub proof fn minimum_bound(ns:Seq<Native>,gs:Seq<Game>,chosen:Flow,alternative:Flow,
    left:Mask,right:Mask,fd:Digest,ci:nat,cr:nat)
    requires game_total(gs)>0,admissible(ns,gs,chosen),admissible(ns,gs,alternative),
        covers(ns,gs,left,right),credit(ns,gs,chosen)==price(ns,gs,left,right),
        forall|i:int|0<=i<ns.len() && ns[i].selected && !ns[i].censored && ns[i].weight>0
            ==> sound_native(#[trigger] ns[i],fd),
        failures(gs,Query::InitiatorReceives,fd)<=ci,failures(gs,Query::ResponderReceives,fd)<=cr,
    ensures ({
        let b=game_total(gs);let v=sum(ns.len(),|i:int|selected(ns[i]));
        let game=game_cap(b,ci,cr,intersection(gs,fd))*native_total(ns);
        sum(ns.len(),|i:int|erroneous(ns[i]))
            <=limited(v,residual(ns,gs,chosen)+game,b)
            <=limited(v,residual(ns,gs,alternative)+game,b)
    }),
{
    finish(ns,gs,chosen,fd,ci,cr);
    let game=game_cap(game_total(gs),ci,cr,intersection(gs,fd))*native_total(ns);
    tickets(ns,gs,chosen,alternative,left,right,game);
}

}
