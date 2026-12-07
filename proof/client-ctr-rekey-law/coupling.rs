// Lazy independent keyed permutations. Each installed table survives reuse.
use vstd::prelude::*;
use crate::{history::Outcome,law,permutation::*,support::{self,b,Triple}};
verus! {
pub struct Entry {pub origin:nat,pub p:Perm}
pub struct State {pub k:nat,pub v:nat,pub db:Map<nat,Entry>,pub out:Outcome,pub at:nat}
pub struct Reply {pub output:Triple,pub k:nat,pub v:nat}
pub open spec fn get(e:Entry,v:nat,i:nat) -> nat {
    (e.p.f)(relative(e.origin,support::ctr(v,i+1)))
}
pub open spec fn reply(e:Entry,v:nat) -> Reply {
    Reply{output:Triple{a:get(e,v,0),b:get(e,v,1),c:get(e,v,2)},
        k:get(e,v,3)*b()+get(e,v,4),v:get(e,v,5)}
}
pub open spec fn table(s:State,t:Ticket,tail:Perm) -> Map<nat,Entry> {
    if s.db.contains_key(s.k) {s.db} else {
        s.db.insert(s.k,Entry{origin:s.v,p:compose(six(t),tail)})
    }
}
pub open spec fn advance(s:State,t:Ticket,tail:Perm) -> State {
    let db=table(s,t,tail);let r=reply(db[s.k],s.v);
    State{k:r.k,v:r.v,db,out:move_out(s.out,s.at,r.output),at:s.at+1}
}
pub open spec fn move_out(o:Outcome,at:nat,x:Triple) -> Outcome {
    match o {Outcome::Waiting(k)=>law::next(k,at as int,support::value(x)),_=>o}
}
pub type Policy=spec_fn(nat,Outcome)->bool;
pub open spec fn live(o:Outcome,at:nat,go:Policy) -> bool {o is Waiting && go(at,o)}
pub open spec fn seed(k:nat,v:nat,db:Map<nat,Entry>) -> State {
    State{k,v,db,out:Outcome::Waiting(0),at:0}
}
pub open spec fn real(s:State,ts:Seq<Ticket>,tails:spec_fn(nat)->Perm,go:Policy) -> Outcome
    decreases ts.len()
{
    if ts.len()==0 || !live(s.out,s.at,go) {s.out} else {
        real(advance(s,ts[0],tails(s.at)),ts.drop_first(),tails,go)
    }
}
pub open spec fn reference(o:Outcome,at:nat,zs:Seq<nat>,go:Policy) -> Outcome
    decreases zs.len()
{
    if zs.len()==0 || !live(o,at,go) {o} else {
        reference(move_out(o,at,support::decode(zs[0])),at+1,zs.drop_first(),go)
    }
}
pub open spec fn inputs(ts:Seq<Ticket>) -> Seq<nat> {Seq::new(ts.len(),|i:int|ts[i].z)}
pub open spec fn labels(ts:Seq<Ticket>) -> Seq<nat> {Seq::new(ts.len(),|i:int|next_key(ts[i].z,ts[i].q))}
pub open spec fn hit(keys:Seq<nat>,used:Seq<nat>) -> bool decreases keys.len() {
    keys.len()>0 && (used.contains(keys[0]) || hit(keys.drop_first(),used.push(keys[0])))
}
// Only an issued successful native call can report an actual rekey collision.
pub open spec fn observed_collision(s:State,ts:Seq<Ticket>,p:spec_fn(nat)->Perm,go:Policy,used:Seq<nat>)->bool
    decreases ts.len()
{
    if ts.len()==0 || !live(s.out,s.at,go) {false} else {
        let next=advance(s,ts[0],p(s.at));
        used.contains(next.k) || observed_collision(next,ts.drop_first(),p,go,used.push(next.k))
    }
}
pub proof fn fresh_response(s:State,t:Ticket,tail:Perm)
    requires !s.db.contains_key(s.k),s.v<b(),legal(t),fixes_tail(tail),
    ensures advance(s,t,tail).out==move_out(s.out,s.at,support::decode(t.z)),
        advance(s,t,tail).k==next_key(t.z,t.q),advance(s,t,tail).v==next_v(t),
        advance(s,t,tail).db==s.db.insert(s.k,Entry{origin:s.v,p:compose(six(t),tail)})
{
    layout(t);
    rebased(s.v,0);rebased(s.v,1);rebased(s.v,2);
    rebased(s.v,3);rebased(s.v,4);rebased(s.v,5);
    assert forall|i:nat| i<6 implies (#[trigger] (tail.f)(i))==i by {}
}
pub proof fn coupled(s:State,ts:Seq<Ticket>,tails:spec_fn(nat)->Perm,go:Policy,used:Seq<nat>)
    requires s.v<b(),!s.db.contains_key(s.k),used.contains(s.k),
        forall|k:nat| #[trigger] s.db.contains_key(k) ==> used.contains(k),
        forall|i:int| 0<=i<ts.len() ==> legal(#[trigger] ts[i]),
        forall|i:nat| fixes_tail(#[trigger] tails(i)),
        !hit(labels(ts),used),
    ensures real(s,ts,tails,go)==reference(s.out,s.at,inputs(ts),go),
        !observed_collision(s,ts,tails,go,used),
    decreases ts.len()
{
    if ts.len()>0 && live(s.out,s.at,go) {
        let t=ts[0];let next=advance(s,t,tails(s.at));
        fresh_response(s,t,tails(s.at));layout(t);
        let rest=ts.drop_first();let u=used.push(next.k);
        assert(inputs(rest) =~= inputs(ts).drop_first());
        assert(labels(rest) =~= labels(ts).drop_first());
        assert forall|j:int| 0<=j<rest.len() implies legal(#[trigger] rest[j]) by {assert(rest[j]==ts[j+1]);}
        assert forall|k:nat| #[trigger] next.db.contains_key(k) implies u.contains(k) by {
            if k!=s.k {assert(s.db.contains_key(k));}
            assert(used.contains(k));let i=choose|i:int| 0<=i<used.len() && used[i]==k;assert(u[i]==k);
        }
        assert(u[used.len() as int]==next.k);coupled(next,rest,tails,go,u);
    }
}
pub proof fn reused(s:State,t:Ticket,u:Ticket,a:Perm,c:Perm)
    requires s.db.contains_key(s.k),
    ensures advance(s,t,a)==advance(s,u,c),advance(s,t,a).db==s.db
{}
// Even after a rekey collision the stored permutation preserves scalar support.
pub open spec fn sound(e:Entry)->bool {e.origin<b() && valid(e.p)}
pub open spec fn sound_db(db:Map<nat,Entry>)->bool {
    forall|k:nat| #[trigger] db.contains_key(k) ==> sound(db[k])
}
pub proof fn distinct_response(e:Entry,v:nat)
    requires sound(e),v<b(),
    ensures support::good(reply(e,v).output),reply(e,v).v<b(),reply(e,v).k<b()*b()
{
    let p=e.p;
    assert forall|i:nat,j:nat| #![trigger get(e,v,i),get(e,v,j)] i<6 && j<6 && get(e,v,i)==get(e,v,j) implies i==j by {
        let x=support::ctr(v,i+1);let y=support::ctr(v,j+1);
        let a=relative(e.origin,x);let c=relative(e.origin,y);
        assert((p.inv)((p.f)(a))==a && (p.inv)((p.f)(c))==c);
        rebased(e.origin,x);rebased(e.origin,y);rebased(v,i);rebased(v,j);
    }
}
pub proof fn honest_step(s:State,t:Ticket,p:Perm)
    requires sound_db(s.db),s.v<b(),legal(t),fixes_tail(p),s.out is Waiting,s.out->Waiting_0<=99,
    ensures sound_db(advance(s,t,p).db),advance(s,t,p).v<b(),advance(s,t,p).k<b()*b(),
      ({let x=reply(table(s,t,p)[s.k],s.v).output;
        support::good(x) && advance(s,t,p).out==if s.out->Waiting_0==99 {Outcome::Unscaled(s.at as int)}
          else if support::value(x)>=crate::history::prime() {Outcome::Waiting(s.out->Waiting_0+1)}
          else {Outcome::Scale(s.at as int,support::value(x))}})
{
    let db=table(s,t,p);
    if !s.db.contains_key(s.k) {layout(t);composed(six(t),p);}
    assert forall|k:nat| #[trigger] db.contains_key(k) implies sound(db[k]) by {if k!=s.k {assert(s.db.contains_key(k));}}
    distinct_response(db[s.k],s.v);let x=reply(db[s.k],s.v).output;
    support::encode_ticket(x);law::classified(s.out->Waiting_0,s.at as int,support::value(x));
}
} // verus!
