//! Exact original optional-ticket columns from sparse occurrence-index flows.
use crate::{adaptive_law as law, adaptive_mixture as mixture, envelope as host, horizon, silent_stop as silent, supported, tape_law};
use vstd::prelude::*;

verus! {

pub type Weighted<T> = Seq<(T, nat)>;

pub struct Arc {
    pub left: nat,
    pub right: nat,
    pub weight: nat,
}

pub open spec fn weighted<T>(rows: Weighted<T>, score: spec_fn(T) -> nat) -> nat {
    law::sum(rows, |row: (T,nat)| row.1 * score(row.0))
}

pub open spec fn total<T>(rows: Weighted<T>) -> nat {
    weighted(rows, |_:T| 1)
}

pub open spec fn expand<T>(rows: Weighted<T>) -> Seq<T>
    decreases rows.len(),
{
    if rows.len()==0 { seq![] } else {
        let last = rows.last();
        expand(rows.drop_last()) + Seq::new(last.1, |_:int| last.0)
    }
}

proof fn sum_append<T>(left: Seq<T>, right: Seq<T>, score: spec_fn(T) -> nat)
    ensures law::sum(left+right,score) == law::sum(left,score)+law::sum(right,score),
    decreases right.len(),
{
    if right.len()==0 {
        assert(left+right =~= left);
    } else {
        assert((left+right).drop_last() =~= left+right.drop_last());
        assert((left+right).last() == right.last());
        sum_append(left,right.drop_last(),score);
    }
}

proof fn repeated<T>(value:T, copies:nat, score: spec_fn(T) -> nat)
    ensures law::sum(Seq::new(copies,|_:int| value),score) == copies*score(value),
    decreases copies,
{
    let xs = Seq::new(copies,|_:int| value);
    if copies>0 {
        let prev = (copies-1) as nat;
        repeated(value,prev,score);
        assert(xs.drop_last() =~= Seq::new(prev,|_:int| value));
        assert(xs.last()==value);
        assert(copies*score(value) == prev*score(value)+score(value)) by(nonlinear_arith)
            requires copies==prev+1;
    } else {
        assert(xs.len()==0);
        assert(copies*score(value)==0) by(nonlinear_arith) requires copies==0;
    }
}

pub proof fn expansion<T>(rows: Weighted<T>,score: spec_fn(T) -> nat)
    ensures expand(rows).len()==total(rows), law::sum(expand(rows),score)==weighted(rows,score),
    decreases rows.len(),
{
    if rows.len()>0 {
        let prev = rows.drop_last();
        let (value,copies) = rows.last();
        expansion(prev,score);
        repeated(value,copies,score);
        sum_append(expand(prev),Seq::new(copies,|_:int| value),score);
        assert(copies*1nat==copies) by(nonlinear_arith);
    }
}

pub open spec fn at<T>(rows: Weighted<T>, i:nat) -> T {
    if i<rows.len() { rows[i as int].0 } else { arbitrary() }
}

pub open spec fn arc_mass(arcs: Seq<Arc>, index:spec_fn(Arc)->nat, i:nat) -> nat {
    law::sum(arcs,|arc:Arc| if index(arc)==i {arc.weight} else {0})
}

pub open spec fn balanced<T>(rows: Weighted<T>, arcs:Seq<Arc>, index:spec_fn(Arc)->nat) -> bool {
    &&& forall|j:int| 0<=j<arcs.len() ==> index(#[trigger] arcs[j])<rows.len()
    &&& forall|i:nat| i<rows.len() ==> #[trigger] arc_mass(arcs,index,i)==rows[i as int].1
}

pub open spec fn debit<T>(rows:Weighted<T>, i:nat, amount:nat) -> Weighted<T> {
    rows.update(i as int,(rows[i as int].0,(rows[i as int].1-amount) as nat))
}

proof fn debit_weight<T>(rows:Weighted<T>,i:nat,amount:nat,score:spec_fn(T)->nat)
    requires i<rows.len(), amount<=rows[i as int].1,
    ensures weighted(rows,score)==weighted(debit(rows,i,amount),score)+amount*score(at(rows,i)),
    decreases rows.len(),
{
    let prior = rows.drop_last();
    let now = debit(rows,i,amount);
    if i<prior.len() {
        assert(prior[i as int]==rows[i as int]);
        debit_weight(prior,i,amount,score);
        assert(at(prior,i)==at(rows,i));
        assert(now.drop_last() =~= debit(prior,i,amount));
        assert(now.last()==rows.last());
    } else {
        assert(i==rows.len()-1);
        assert(now.drop_last() =~= prior);
        let w = rows[i as int].1;
        let v = score(at(rows,i));
        let reduced = (w-amount) as nat;
        assert(now.last().0==rows.last().0 && now.last().1==reduced);
        assert(w*v==reduced*v+amount*v) by(nonlinear_arith) requires w==reduced+amount;
    }
}

proof fn sum_zero<T>(rows: Weighted<T>,score:spec_fn(T)->nat)
    requires forall|i:int| 0<=i<rows.len() ==> (#[trigger] rows[i]).1==0,
    ensures weighted(rows,score)==0,
    decreases rows.len(),
{
    if rows.len()>0 {
        let prev=rows.drop_last();
        assert forall|i:int| 0<=i<prev.len() implies (#[trigger] prev[i]).1==0 by { assert(prev[i]==rows[i]); }
        sum_zero(prev,score);
        assert(rows.last()==rows[rows.len()-1]);
        assert(0nat*score(rows.last().0)==0) by(nonlinear_arith);
    }
}

pub open spec fn edge_score<T>(rows:Weighted<T>,index:spec_fn(Arc)->nat,score:spec_fn(T)->nat)
    -> spec_fn(Arc)->nat
{
    |arc:Arc| arc.weight * score(at(rows,index(arc)))
}

// The proof debits the designated occurrence, not its ticket value; equal
// ticket values at different indices continue to have independent balances.
pub proof fn marginal<T>(rows:Weighted<T>,arcs:Seq<Arc>,index:spec_fn(Arc)->nat,score:spec_fn(T)->nat)
    requires balanced(rows,arcs,index),
    ensures law::sum(arcs,edge_score(rows,index,score))==weighted(rows,score),
    decreases arcs.len(),
{
    if arcs.len()==0 {
        assert forall|i:int| 0<=i<rows.len() implies (#[trigger] rows[i]).1==0 by {
            assert(arc_mass(arcs,index,i as nat)==rows[i].1);
            assert(arc_mass(arcs,index,i as nat)==0);
        }
        sum_zero(rows,score);
    } else {
        let prev=arcs.drop_last();
        let last=arcs.last();
        assert(last==arcs[arcs.len()-1]);
        let i=index(last);
        assert(arc_mass(arcs,index,i)==arc_mass(prev,index,i)+last.weight);
        let reduced=debit(rows,i,last.weight);
        assert forall|j:int| 0<=j<prev.len() implies index(#[trigger] prev[j])<reduced.len() by {
            assert(prev[j]==arcs[j]);
        }
        assert forall|j:nat| j<reduced.len() implies #[trigger] arc_mass(prev,index,j)==reduced[j as int].1 by {
            assert(arc_mass(arcs,index,j)==arc_mass(prev,index,j)+if i==j { last.weight } else { 0nat });
            assert(arc_mass(arcs,index,j)==rows[j as int].1);
        }
        marginal(reduced,prev,index,score);
        debit_weight(rows,i,last.weight,score);
        let before=edge_score(rows,index,score);
        let after=edge_score(reduced,index,score);
        assert(before =~= after) by {
            assert forall|arc:Arc| #[trigger] before(arc)==after(arc) by {
                let j=index(arc);
                assert(at(rows,j)==at(reduced,j));
            }
        }
        assert(law::sum(arcs,before)==law::sum(prev,before)+last.weight*score(at(rows,i)));
    }
}

pub open spec fn pair<L,R>(left:Weighted<L>,right:Weighted<R>,arc:Arc) -> (L,R) {
    (at(left,arc.left),at(right,arc.right))
}

pub open spec fn paired<L,R>(left:Weighted<L>,right:Weighted<R>,arcs:Seq<Arc>) -> Weighted<(L,R)> {
    arcs.map_values(|arc:Arc| (pair(left,right,arc),arc.weight))
}

pub open spec fn exact_transport<L,R>(left:Weighted<L>,right:Weighted<R>,arcs:Seq<Arc>) -> bool {
    balanced(left,arcs,|e:Arc| e.left) && balanced(right,arcs,|e:Arc| e.right)
}

proof fn edge_expansion<L,R>(left:Weighted<L>,right:Weighted<R>,arcs:Seq<Arc>,score:spec_fn((L,R))->nat)
    ensures weighted(paired(left,right,arcs),score)
        == law::sum(arcs,|a:Arc| a.weight*score(pair(left,right,a))),
    decreases arcs.len(),
{
    if arcs.len()>0 {
        let prev=arcs.drop_last();
        let rows=paired(left,right,arcs);
        edge_expansion(left,right,prev,score);
        assert(rows.drop_last() =~= paired(left,right,prev));
        assert(rows.last()==(pair(left,right,arcs.last()),arcs.last().weight));
    }
}

pub proof fn expanded_columns<L,R>(left:Weighted<L>,right:Weighted<R>,arcs:Seq<Arc>)
    requires exact_transport(left,right,arcs),
    ensures
        total(left)==total(right),
        law::columns(expand(left),expand(right),expand(paired(left,right,arcs)),total(left)),
{
    let l=expand(left);
    let r=expand(right);
    let p=expand(paired(left,right,arcs));
    let lindex=|e:Arc| e.left;
    let rindex=|e:Arc| e.right;
    assert forall|f:spec_fn(L)->nat| #[trigger] law::sum(l,f)==law::sum(p,|x:(L,R)| f(x.0)) by {
        let lifted=|x:(L,R)| f(x.0);
        expansion(left,f);
        expansion(paired(left,right,arcs),lifted);
        edge_expansion(left,right,arcs,lifted);
        marginal(left,arcs,lindex,f);
        let score=|a:Arc| a.weight*lifted(pair(left,right,a));
        assert(score =~= edge_score(left,lindex,f));
    }
    assert forall|f:spec_fn(R)->nat| #[trigger] law::sum(r,f)==law::sum(p,|x:(L,R)| f(x.1)) by {
        let lifted=|x:(L,R)| f(x.1);
        expansion(right,f);
        expansion(paired(left,right,arcs),lifted);
        edge_expansion(left,right,arcs,lifted);
        marginal(right,arcs,rindex,f);
        let score=|a:Arc| a.weight*lifted(pair(left,right,a));
        assert(score =~= edge_score(right,rindex,f));
    }
    let lones=|_:L| 1nat;
    let rones=|_:R| 1nat;
    let pones=|_:(L,R)| 1nat;
    expansion(left,lones);
    expansion(right,rones);
    expansion(paired(left,right,arcs),pones);
    assert(pones =~= |x:(L,R)| lones(x.0));
    assert(pones =~= |x:(L,R)| rones(x.1));
    assert(law::sum(l,lones)==law::sum(p,|x:(L,R)| lones(x.0)));
    assert(law::sum(r,rones)==law::sum(p,|x:(L,R)| rones(x.1)));
}

pub open spec fn qualify<L,R,T>(support:supported::Support<L,R,T>,h:Seq<T>,p:law::Pair<L,R,T>) -> bool {
    match (p.0.1,p.1.1) {
        (Some(left),Some(right)) => left==right && support(p.0.0,p.1.0,h.push(left)),
        _ => false,
    }
}

pub open spec fn sparse_kept<L,R,T>(left:Weighted<law::Ticket<L,T>>,right:Weighted<law::Ticket<R,T>>,
    arcs:Seq<Arc>,support:supported::Support<L,R,T>,h:Seq<T>,
) -> nat {
    law::sum(arcs,|a:Arc| if qualify(support,h,pair(left,right,a)) {a.weight} else {0})
}

pub proof fn sparse_matches_kept<L,R,T>(left:Weighted<law::Ticket<L,T>>,right:Weighted<law::Ticket<R,T>>,
    arcs:Seq<Arc>,support:supported::Support<L,R,T>,h:Seq<T>,
)
    ensures sparse_kept(left,right,arcs,support,h)
        == supported::kept(support,h,expand(paired(left,right,arcs))),
{
    let indicator = |p:law::Pair<L,R,T>| if supported::retain(support,h,p) {1nat} else {0};
    expansion(paired(left,right,arcs),indicator);
    edge_expansion(left,right,arcs,indicator);
    let a = |a:Arc| a.weight*indicator(pair(left,right,a));
    let b = |a:Arc| if qualify(support,h,pair(left,right,a)) {a.weight} else {0};
    assert forall|e:Arc| #[trigger] a(e)==b(e) by {
        let p=pair(left,right,e);
        assert(qualify(support,h,p)==supported::retain(support,h,p));
        assert(e.weight*indicator(p)==b(e)) by(nonlinear_arith)
            requires indicator(p) == if qualify(support,h,p) {1nat} else {0},
                b(e)==if qualify(support,h,p) {e.weight} else {0};
    }
    assert(a =~= b);
}

proof fn mapped_sum<A,B>(rows:Seq<A>,map:spec_fn(A)->B,score:spec_fn(B)->nat)
    ensures law::sum(rows.map_values(map),score)==law::sum(rows,|x:A| score(map(x))),
    decreases rows.len(),
{
    if rows.len()>0 {
        let prev=rows.drop_last();
        let out=rows.map_values(map);
        mapped_sum(prev,map,score);
        assert(out.drop_last() =~= prev.map_values(map));
        assert(out.last()==map(rows.last()));
    }
}

pub open spec fn map_pair<L,R,X,Y>(p:(L,R),fl:spec_fn(L)->X,fr:spec_fn(R)->Y) -> (X,Y) {
    (fl(p.0),fr(p.1))
}

proof fn mapped_columns<L,R,X,Y>(left:Seq<L>,right:Seq<R>,pairs:Seq<(L,R)>,
    fl:spec_fn(L)->X,fr:spec_fn(R)->Y,n:nat,
)
    requires law::columns(left,right,pairs,n),
    ensures law::columns(left.map_values(fl),right.map_values(fr),pairs.map_values(|p| map_pair(p,fl,fr)),n),
{
    let fp=|p:(L,R)| map_pair(p,fl,fr);
    let l=left.map_values(fl);
    let r=right.map_values(fr);
    let p=pairs.map_values(fp);
    assert forall|f:spec_fn(X)->nat| #[trigger] law::sum(l,f)==law::sum(p,|x:(X,Y)| f(x.0)) by {
        let raw=|x:L| f(fl(x));
        let proj=|x:(X,Y)| f(x.0);
        mapped_sum(left,fl,f);
        mapped_sum(pairs,fp,proj);
        let via_pair=|x:(L,R)| proj(fp(x));
        let from_left=|x:(L,R)| raw(x.0);
        assert(via_pair =~= from_left);
        assert(law::sum(left,raw)==law::sum(pairs,from_left));
    }
    assert forall|f:spec_fn(Y)->nat| #[trigger] law::sum(r,f)==law::sum(p,|x:(X,Y)| f(x.1)) by {
        let raw=|x:R| f(fr(x));
        let proj=|x:(X,Y)| f(x.1);
        mapped_sum(right,fr,f);
        mapped_sum(pairs,fp,proj);
        let via_pair=|x:(L,R)| proj(fp(x));
        let from_right=|x:(L,R)| raw(x.1);
        assert(via_pair =~= from_right);
        assert(law::sum(right,raw)==law::sum(pairs,from_right));
    }
}

pub type ReplyTicket<S,H,E> = law::Ticket<S,host::Reply<H,E>>;
pub type ReplyPair<L,R,H,E> = law::Pair<L,R,host::Reply<H,E>>;
pub type RoundPair<L,R,A,H,E> = law::Pair<L,R,host::Round<A,H,E>>;

pub open spec fn labeled<L,R,A,H,E>(p:ReplyPair<L,R,H,E>,a:A) -> RoundPair<L,R,A,H,E> {
    (mixture::ticket(p.0,a),mixture::ticket(p.1,a))
}

pub open spec fn action_kept<L,R,A,H,E>(left:Weighted<ReplyTicket<L,H,E>>,right:Weighted<ReplyTicket<R,H,E>>,
    arcs:Seq<Arc>,support:supported::Support<L,R,host::Round<A,H,E>>,h:host::History<A,H,E>,a:A,
) -> nat {
    law::sum(arcs,|edge:Arc|
        if qualify(support,h,labeled(pair(left,right,edge),a)) {edge.weight} else {0})
}

pub proof fn original_optional_action<L,R,A,H,E>(s:mixture::Original<L,R,A,H,E>,x:L,y:R,
    h:host::History<A,H,E>,a:A,left:Weighted<ReplyTicket<L,H,E>>,right:Weighted<ReplyTicket<R,H,E>>,
    arcs:Seq<Arc>,n:nat,
)
    requires exact_transport(left,right,arcs), total(left)==n,
        (s.left)(x,h,a)==expand(left), (s.right)(y,h,a)==expand(right),
        (s.pair)(x,y,h,a)==expand(paired(left,right,arcs)),
    ensures mixture::action_columns(s,x,y,h,a,n),
        supported::kept(s.support,h,mixture::pairing((s.pair)(x,y,h,a),a))
            == action_kept(left,right,arcs,s.support,h,a),
{
    let l=|row:ReplyTicket<L,H,E>| mixture::ticket(row,a);
    let r=|row:ReplyTicket<R,H,E>| mixture::ticket(row,a);
    let p=|row:ReplyPair<L,R,H,E>| labeled(row,a);
    let both=|row:ReplyPair<L,R,H,E>| map_pair(row,l,r);
    let raw=expand(paired(left,right,arcs));
    assert(p =~= both);
    assert(mixture::pairing((s.pair)(x,y,h,a),a) =~= raw.map_values(p));
    expanded_columns(left,right,arcs);
    mapped_columns(expand(left),expand(right),raw,l,r,n);
    let retained=|row:RoundPair<L,R,A,H,E>| if supported::retain(s.support,h,row) {1nat} else {0};
    let indicator=|row:ReplyPair<L,R,H,E>| retained(p(row));
    mapped_sum(raw,p,retained);
    expansion(paired(left,right,arcs),indicator);
    edge_expansion(left,right,arcs,indicator);
    let full=|e:Arc| e.weight*indicator(pair(left,right,e));
    let sparse=|e:Arc| if qualify(s.support,h,labeled(pair(left,right,e),a)) {e.weight} else {0};
    assert forall|edge:Arc| #[trigger] full(edge)==sparse(edge) by {
        let row=labeled(pair(left,right,edge),a);
        assert(qualify(s.support,h,row)==supported::retain(s.support,h,row));
        assert(edge.weight*retained(row)==sparse(edge)) by(nonlinear_arith)
            requires retained(row)==if qualify(s.support,h,row) {1nat} else {0},
                sparse(edge)==if qualify(s.support,h,row) {edge.weight} else {0};
    }
    assert(full =~= sparse);
}

#[verifier::reject_recursive_types(L)]
#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(H)]
#[verifier::reject_recursive_types(E)]
pub struct Tables<L,R,A,H,E> {
    pub left: spec_fn(L,host::History<A,H,E>,A)->Weighted<ReplyTicket<L,H,E>>,
    pub right: spec_fn(R,host::History<A,H,E>,A)->Weighted<ReplyTicket<R,H,E>>,
    pub arcs: spec_fn(L,R,host::History<A,H,E>,A)->Seq<Arc>,
}

pub open spec fn realized<L,R,A,H,E>(s:mixture::Original<L,R,A,H,E>,t:Tables<L,R,A,H,E>,
    x:L,y:R,h:host::History<A,H,E>,a:A,n:nat,
) -> bool {
    let left=(t.left)(x,h,a);
    let right=(t.right)(y,h,a);
    let arcs=(t.arcs)(x,y,h,a);
    &&& exact_transport(left,right,arcs) && total(left)==n
    &&& (s.left)(x,h,a)==expand(left) && (s.right)(y,h,a)==expand(right)
    &&& (s.pair)(x,y,h,a)==expand(paired(left,right,arcs))
}

pub open spec fn retained_cap<L,R,A,H,E>(s:mixture::Original<L,R,A,H,E>,t:Tables<L,R,A,H,E>,
    x:L,y:R,h:host::History<A,H,E>,a:A,keep:nat,
) -> bool {
    action_kept((t.left)(x,h,a),(t.right)(y,h,a),(t.arcs)(x,y,h,a),s.support,h,a)>=keep
}

pub open spec fn policy_uniform<L,R,A,H,E>(s:mixture::Original<L,R,A,H,E>,t:Tables<L,R,A,H,E>,
    n:nat,keep:spec_fn(nat)->nat,end:nat,
) -> bool {
    &&& forall|k:nat| 0<k<=end ==> #[trigger] keep(k)<=n
    &&& forall|x:L,y:R,h:host::History<A,H,E>,a:A| #[trigger] realized(s,t,x,y,h,a,n)
    &&& forall|x:L,y:R,h:host::History<A,H,E>,a:A| h.len()<end
        && (s.support)(x,y,h) && (s.allowed)(host::host_view(h),a)
        ==> #[trigger] retained_cap(s,t,x,y,h,a,keep((end-h.len()) as nat))
}

pub proof fn adaptive_gap<L,R,C,A,H,E>(s:mixture::Original<L,R,A,H,E>,t:Tables<L,R,A,H,E>,
    policy:host::Policy<C,A,H>,tape:C,test:host::Test<C,A,H,E>,
    left_missing:law::Missing<L,host::Round<A,H,E>>,right_missing:law::Missing<R,host::Round<A,H,E>>,
    x:L,y:R,h:host::History<A,H,E>,n:nat,keep:spec_fn(nat)->nat,depth:nat,
)
    requires n>0, policy_uniform(s,t,n,keep,h.len()+depth),
        host::lawful(policy,tape,s.allowed),(s.support)(x,y,h),
    ensures ({
        let left=mixture::original_votes(s.left,policy,tape,test,left_missing,x,h,n,depth);
        let right=mixture::original_votes(s.right,policy,tape,test,right_missing,y,h,n,depth);
        let saved=horizon::product(keep,depth);
        let room=law::volume(n,depth);
        &&& left+saved<=right+room && right+saved<=left+room
    }),
{
    let left=silent::world(s.left,policy,tape);
    let right=silent::world(s.right,policy,tape);
    let joint=mixture::joint(s,policy,tape);
    let stop=host::stop(policy,tape);
    let vote=|v:host::History<A,H,E>| test(tape,v);
    let end=h.len()+depth;
    assert forall|u:L,v:R,w:host::History<A,H,E>| #[trigger] law::columns(left(u,w),right(v,w),joint(u,v,w),n) by {
        let a=host::host_action(policy,tape,w).unwrap_or(arbitrary::<A>());
        assert(realized(s,t,u,v,w,a,n));
        original_optional_action(s,u,v,w,a,(t.left)(u,w,a),(t.right)(v,w,a),(t.arcs)(u,v,w,a),n);
        assert(left(u,w) =~= (s.left)(u,w,a).map_values(|r| mixture::ticket(r,a)));
        assert(right(v,w) =~= (s.right)(v,w,a).map_values(|r| mixture::ticket(r,a)));
    }
    assert forall|u:L,v:R,w:host::History<A,H,E>| #[trigger] joint(u,v,w).len()==n by {
        assert(law::columns(left(u,w),right(v,w),joint(u,v,w),n));
    }
    assert forall|u:L,w:host::History<A,H,E>| #[trigger] left(u,w).len()==n by {
        assert(law::columns(left(u,w),right(y,w),joint(u,y,w),n));
    }
    assert forall|v:R,w:host::History<A,H,E>| #[trigger] right(v,w).len()==n by {
        assert(law::columns(left(x,w),right(v,w),joint(x,v,w),n));
    }
    assert forall|u:L,v:R,w:host::History<A,H,E>| (s.support)(u,v,w) && !stop(w) && w.len()<end
        implies #[trigger] supported::kept(s.support,w,joint(u,v,w))>=keep((end-w.len()) as nat) by {
        let a=host::host_action(policy,tape,w).unwrap();
        assert((s.allowed)(host::host_view(w),a));
        assert(realized(s,t,u,v,w,a,n));
        original_optional_action(s,u,v,w,a,(t.left)(u,w,a),(t.right)(v,w,a),(t.arcs)(u,v,w,a),n);
        assert(retained_cap(s,t,u,v,w,a,keep((end-w.len()) as nat)));
    }
    tape_law::independent(left,x,h,stop,vote,left_missing,n,depth);
    tape_law::independent(right,y,h,stop,vote,right_missing,n,depth);
    law::stopped(left,right,joint,x,y,stop,vote,left_missing,right_missing,h,n,depth);
    supported::bounded_charge(joint,s.support,x,y,h,stop,n,keep,depth,end);
}

}
