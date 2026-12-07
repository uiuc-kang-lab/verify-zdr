pub mod schedule_loss {
use super::*;
use application_prefix::Word;
use literal_observation::{self as ob, Fill, Full, State};
use stopped_public_observer::{cut, Cut, Item, Rule};
verus! {

pub enum Cause { MissingReturn, ExtraReturn, Label, Payload }
pub struct Failure { pub index:nat, pub cause:Cause }
pub open spec fn head<X>(w:Seq<X>, n:nat)->Seq<X> {
    if n<w.len() {w.take(n as int)} else {w}
}
pub open spec fn extent<X,Y>(s:Seq<X>,t:Seq<Y>)->nat {
    if s.len()<t.len() {t.len()} else {s.len()}
}
// Compare at the still-common public prefix. No value is required after a stop.
pub open spec fn unit(done:bool, actual:Option<Item<Full>>, model:Option<Item<u32>>, generated:Option<Full>)->Option<Cause> {
    if done {None} else {match (actual,model) {
        (None,None)=>None,
        (None,Some(_))=>Some(Cause::ExtraReturn),
        (Some(_),None)=>Some(Cause::MissingReturn),
        (Some(a),Some(m))=>if !ob::allowed(a.token) || ob::item(a)!=m {Some(Cause::Label)}
            else if generated!=Some(a.token) {Some(Cause::Payload)} else {None}
    }}
}
pub open spec fn local(fill:Fill, r:Rule<(),Full>, prior:Cut<Full>, actual:Word<Full>,
    model:Word<u32>, i:nat)->Option<Cause> {
    let c=ob::literal((),r,prior,head(actual,i));
    unit(c.done(), if i<actual.len(){Some(actual[i as int])}else{None},
        if i<model.len(){Some(model[i as int])}else{None},
        if i<model.len(){fill(c.seen,model[i as int].token)}else{None})
}
pub open spec fn first(fill:Fill, r:Rule<(),Full>, prior:Cut<Full>, actual:Word<Full>,
    model:Word<u32>, n:nat)->Option<Failure> decreases n {
    if n==0 {None} else {
        let i=(n-1) as nat;
        match first(fill,r,prior,actual,model,i) {
            Some(found)=>Some(found),
            None=>match local(fill,r,prior,actual,model,i) {
                None=>None, Some(cause)=>Some(Failure{index:i,cause})
            }
        }
    }
}
proof fn head_step<X>(w:Seq<X>,i:nat)
    ensures i<w.len() ==> head(w,i+1).len()>0 && head(w,i+1).drop_last()==head(w,i)
        && head(w,i+1).last()==w[i as int],
        i>=w.len() ==> head(w,i+1)==head(w,i)
{
    if i<w.len() {assert(head(w,i+1).drop_last() =~= head(w,i));}
}
pub proof fn prefix(fill:Fill,r:Rule<(),Full>,prior:Cut<Full>,actual:Word<Full>,model:Word<u32>,n:nat)
    ensures ({
        let p=ob::replay(fill,r,prior,head(model,n));
        let c=ob::literal((),r,prior,head(actual,n));
        match first(fill,r,prior,actual,model,n) {
            None=>!p.missing && p.cut==c,
            Some(f)=>f.index<n && first(fill,r,prior,actual,model,f.index).is_none()
                && local(fill,r,prior,actual,model,f.index)==Some(f.cause)
                && !ob::literal((),r,prior,head(actual,f.index)).done()
        }
    }), decreases n,
{
    if n==0 {
        assert(head(actual,0) =~= Seq::<Item<Full>>::empty());
        assert(head(model,0) =~= Seq::<Item<u32>>::empty());
    } else {
        let i=(n-1) as nat;
        prefix(fill,r,prior,actual,model,i);
        head_step(actual,i); head_step(model,i);
        if first(fill,r,prior,actual,model,i).is_none() && local(fill,r,prior,actual,model,i).is_none() {
            let c=ob::literal((),r,prior,head(actual,i));
            if !c.done() && i<actual.len() {
                let a=actual[i as int]; let m=model[i as int];
                assert(i<model.len() && ob::item(a)==m && fill(c.seen,m.token)==Some(a.token));
                assert(Item{token:a.token,terminal:m.terminal}==a);
            }
        }
    }
}
pub open spec fn verdict(fill:Fill,r:Rule<(),Full>,prior:Cut<Full>,actual:Word<Full>,model:Word<u32>)->Option<Failure> {
    first(fill,r,prior,actual,model,extent(actual,model))
}
pub open spec fn charge<T>(l:Law<T>,word:spec_fn(T)->Word<Full>,code:spec_fn(T)->Word<u32>,
    fill:Fill,r:Rule<(),Full>,prior:Cut<Full>,schedule:bool)->nat {
    stopped_public_law::yes(l,|a:T|match verdict(fill,r,prior,word(a),code(a)) {
        None=>false, Some(f)=>schedule==(f.cause!=Cause::Payload)
    })
}
pub open spec fn total<T>(l:Law<T>,word:spec_fn(T)->Word<Full>,code:spec_fn(T)->Word<u32>,
    fill:Fill,r:Rule<(),Full>,prior:Cut<Full>)->nat {
    charge(l,word,code,fill,r,prior,true)+charge(l,word,code,fill,r,prior,false)
}
pub proof fn add_vote<T>(l:Law<T>,f:spec_fn(T)->bool)
    requires l.len()>0,
    ensures stopped_public_law::yes(l,f)==stopped_public_law::yes(l.drop_last(),f)+
        (if f(l.last().0){l.last().1}else{0nat}),
{
    let g=|a:T|if f(a){1nat}else{0nat};
    assert(stopped_public_law::yes(l,f)==expectation(l,g));
    assert(stopped_public_law::yes(l.drop_last(),f)==expectation(l.drop_last(),g));
    assert(l.last().1*g(l.last().0)==if f(l.last().0){l.last().1}else{0nat}) by(nonlinear_arith)
        requires g(l.last().0)==(if f(l.last().0){1nat}else{0nat});
}
pub proof fn counted<T>(l:Law<T>,word:spec_fn(T)->Word<Full>,code:spec_fn(T)->Word<u32>,
    fill:Fill,r:Rule<(),Full>,prior:Cut<Full>,test:spec_fn(State)->bool)
    ensures ({
        let f=ob::tester(fill,r,prior,test); let rule=ob::coarse(fill,r,prior);
        let model=stopped_public_law::yes(l,|a:T|f(cut((),rule,code(a))));
        let actual=ob::accepts(l,word,r,prior,test);
        let e=total(l,word,code,fill,r,prior);
        &&& actual<=weight(l) && e<=weight(l)
        &&& actual<=model+e && model<=actual+e
    }), decreases l.len(),
{
    if l.len()>0 {
        let p=l.drop_last();let (a,w)=l.last();
        counted(p,word,code,fill,r,prior,test);
        let f=ob::tester(fill,r,prior,test);let rule=ob::coarse(fill,r,prior);
        let seen=word(a);let model=code(a);let n=extent(seen,model);
        prefix(fill,r,prior,seen,model,n);ob::stopped_model(fill,r,prior,model);
        add_vote(l,|x:T|f(cut((),rule,code(x))));
        add_vote(l,|x:T|ob::native_vote(r,prior,test,word(x)));
        add_vote(l,|x:T|match verdict(fill,r,prior,word(x),code(x)){None=>false,Some(z)=>z.cause!=Cause::Payload});
        add_vote(l,|x:T|match verdict(fill,r,prior,word(x),code(x)){None=>false,Some(z)=>z.cause==Cause::Payload});
        match verdict(fill,r,prior,seen,model) {
            None=>{ assert(ob::native_vote(r,prior,test,seen)==f(cut((),rule,model))); },
            Some(z)=>{if z.cause==Cause::Payload {}else{}}
        }
    }
}
// Two admitted first returns with the same public code and unequal bytes cannot
// both be reconstructed by a deterministic fill on the same retained history.
pub proof fn ambiguous(prior:Cut<Full>,r:Rule<(),Full>,fill:Fill,a:Item<Full>,b:Item<Full>,u:nat,v:nat)
    requires !prior.done(),ob::allowed(a.token),ob::allowed(b.token),
        ob::item(a)==ob::item(b),a.token!=b.token,
    ensures ({
        let pop=seq![(false,u),(true,v)];
        let word=|right:bool|seq![if right{b}else{a}];
        let code=|_:bool|seq![ob::item(a)];
        &&& charge(pop,word,code,fill,r,prior,true)==0
        &&& charge(pop,word,code,fill,r,prior,false)>=if u<v{u}else{v}
    }),
{
    reveal_with_fuel(first,3);
    reveal_with_fuel(expectation,4);
    let pop=seq![(false,u),(true,v)];
    let word=|right:bool|seq![if right{b}else{a}];
    let code=|_:bool|seq![ob::item(a)];
    let packet=|x:bool|match verdict(fill,r,prior,word(x),code(x)){None=>false,Some(f)=>f.cause==Cause::Payload};
    let timing=|x:bool|match verdict(fill,r,prior,word(x),code(x)){None=>false,Some(f)=>f.cause!=Cause::Payload};
    assert(head(word(false),0).len()==0 && head(word(true),0).len()==0);
    assert(timing(false)==false && timing(true)==false);
    assert(packet(false) || packet(true));
    add_vote(pop,packet);add_vote(pop.drop_last(),packet);
    add_vote(pop,timing);add_vote(pop.drop_last(),timing);
}

}
}
