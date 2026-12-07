// The detector compares literal public transfers on the same source row.
pub mod literal_observation {
use super::*;
use application_prefix::{Word,TestCut};
use stopped_public_observer::{Item,Cut,Rule,cut,step,Transfer};
verus! {
pub struct Full {pub kind:u8,pub phase:u8,pub source:u8,pub destination:u8,pub bytes:Seq<u8>}
pub open spec fn view(t:&Transfer)->Full{Full{kind:t.kind,phase:t.phase,source:t.source,destination:t.destination,bytes:t.bytes@}}
pub open spec fn raw(h:Word<Transfer>)->Word<Full>{h.map(|_,i:Item<Transfer>|Item{token:view(&i.token),terminal:i.terminal})}
pub open spec fn allowed(a:Full)->bool{a.kind<2 && a.phase<5 && a.source<5 && a.destination<5 && a.bytes.len()<65536}
pub type Fill=spec_fn(Word<Full>,u32)->Option<Full>;
pub struct State{pub cut:Cut<Full>,pub missing:bool}
pub open spec fn code(t:Full)->u32{native_receipt::pack(t.kind,t.phase,t.source,t.destination,t.bytes.len() as u16)}
pub open spec fn item(x:Item<Full>)->Item<u32>{Item{token:code(x.token),terminal:x.terminal}}
pub open spec fn project(x:Word<Full>)->Word<u32>{x.map(|_,a:Item<Full>|item(a))}
pub open spec fn literal<F>(s:(),r:Rule<(),F>,prior:Cut<F>,x:Word<F>)->Cut<F> decreases x.len(){
    if x.len()==0{prior}else{step(s,r,literal(s,r,prior,x.drop_last()),x.last())}
}
pub open spec fn apply(fill:Fill,r:Rule<(),Full>,p:State,x:Item<u32>)->State {
    if p.missing || p.cut.done(){p}else{
        match fill(p.cut.seen,x.token){
            Some(a)=>if allowed(a) && code(a)==x.token {
                State{cut:step((),r,p.cut,Item{token:a,terminal:x.terminal}),missing:false}
            }else{State{cut:p.cut,missing:true}},
            None=>State{cut:p.cut,missing:true}
        }
    }
}
pub open spec fn replay(fill:Fill,r:Rule<(),Full>,prior:Cut<Full>,x:Word<u32>)->State decreases x.len(){
    if x.len()==0{State{cut:prior,missing:false}}else{apply(fill,r,replay(fill,r,prior,x.drop_last()),x.last())}
}
pub open spec fn closed(p:State)->bool{p.missing || p.cut.done()}
pub open spec fn coarse(fill:Fill,r:Rule<(),Full>,prior:Cut<Full>)->Rule<(),u32>{
    |_,h:Word<u32>|closed(replay(fill,r,prior,h))
}
pub open spec fn first(fill:Fill,r:Rule<(),Full>,prior:Cut<Full>,x:Word<Full>)->Option<nat> decreases x.len(){
    if x.len()==0 {None}else{
        let before=x.drop_last();
        match first(fill,r,prior,before){Some(i)=>Some(i),None=>{
            let old=literal((),r,prior,before);let a=x.last().token;
            if old.done() || (allowed(a) && fill(old.seen,code(a))==Some(a)) {None}
            else{Some(before.len())}
        }}
    }
}
pub proof fn stopped_model(fill:Fill,r:Rule<(),Full>,prior:Cut<Full>,w:Word<u32>)
    ensures ({let rule=coarse(fill,r,prior);let c=cut((),rule,w);let p=replay(fill,r,prior,w);
        &&& replay(fill,r,prior,c.seen)==p && c.done()==closed(p)
        &&& !c.done() ==> c.seen==w}),decreases w.len(),
{
    let rule=coarse(fill,r,prior);stopped_public_observer::shape((),rule,w);
    if w.len()>0{
        let before=w.drop_last();let c=cut((),rule,before);stopped_model(fill,r,prior,before);
        if !c.done(){
            assert(before.push(w.last()) =~= w);
            let p=apply(fill,r,replay(fill,r,prior,before),w.last());
            if w.last().terminal && !p.missing {
                match fill(replay(fill,r,prior,before).cut.seen,w.last().token){None=>{},Some(a)=>{}}
            }
        }
    }else{assert(w =~= Seq::empty());}
}
pub proof fn honest(fill:Fill,r:Rule<(),Full>,prior:Cut<Full>,x:Word<Full>)
    ensures ({let w=project(x);let simulated=replay(fill,r,prior,cut((),coarse(fill,r,prior),w).seen);
        first(fill,r,prior,x).is_none() ==> !simulated.missing && simulated.cut==literal((),r,prior,x)}),decreases x.len(),
{
    let w=project(x);stopped_model(fill,r,prior,w);
    if x.len()>0 && first(fill,r,prior,x).is_none() {
        let p=x.drop_last();let h=project(p);assert(w.drop_last() =~= h);assert(w.last()==item(x.last()));
        honest(fill,r,prior,p);stopped_model(fill,r,prior,h);
        let c=literal((),r,prior,p);let a=x.last().token;
        if !c.done(){assert(allowed(a) && fill(c.seen,code(a))==Some(a));}
    }
}
pub proof fn witness(fill:Fill,r:Rule<(),Full>,prior:Cut<Full>,x:Word<Full>,i:nat)
    requires first(fill,r,prior,x)==Some(i),
    ensures i<x.len(),first(fill,r,prior,x.take(i as int)).is_none(),
        ({let c=literal((),r,prior,x.take(i as int));let a=x[i as int].token;
            !c.done() && (!allowed(a) || fill(c.seen,code(a))!=Some(a))}),
    decreases x.len(),
{
    if x.len()>0{let p=x.drop_last();if first(fill,r,prior,p).is_some(){witness(fill,r,prior,p,i);
        assert(x.take(i as int) =~= p.take(i as int));assert(p[i as int]==x[i as int]);}
        else {assert(i==p.len());assert(x.take(i as int) =~= p);assert(x[i as int]==x.last());}}
}
pub open spec fn tester(fill:Fill,r:Rule<(),Full>,prior:Cut<Full>,test:spec_fn(State)->bool)->TestCut<u32>{
    |c:Cut<u32>|test(replay(fill,r,prior,c.seen))
}
pub open spec fn native_vote(r:Rule<(),Full>,prior:Cut<Full>,test:spec_fn(State)->bool,x:Word<Full>)->bool{
    test(State{cut:literal((),r,prior,x),missing:false})
}
pub open spec fn errors<T>(l:Law<T>,word:spec_fn(T)->Word<Full>,fill:Fill,r:Rule<(),Full>,prior:Cut<Full>)->nat{
    stopped_public_law::yes(l,|a:T|first(fill,r,prior,word(a)).is_some())
}
pub open spec fn accepts<T>(l:Law<T>,word:spec_fn(T)->Word<Full>,r:Rule<(),Full>,prior:Cut<Full>,test:spec_fn(State)->bool)->nat{
    stopped_public_law::yes(l,|a:T|native_vote(r,prior,test,word(a)))
}
proof fn one<T>(l:Law<T>,f:spec_fn(T)->bool)
    requires l.len()>0,ensures stopped_public_law::yes(l,f)==stopped_public_law::yes(l.drop_last(),f)+
        (if f(l.last().0){l.last().1}else{0nat}),
{
    let g=|a:T|if f(a){1nat}else{0nat};
    assert(stopped_public_law::yes(l,f)==expectation(l,g));
    assert(stopped_public_law::yes(l.drop_last(),f)==expectation(l.drop_last(),g));
    assert(l.last().1*g(l.last().0)==if f(l.last().0){l.last().1}else{0nat}) by(nonlinear_arith)
        requires g(l.last().0)==(if f(l.last().0){1nat}else{0nat});
}
pub proof fn counted<T>(l:Law<T>,word:spec_fn(T)->Word<Full>,coded:spec_fn(T)->Word<u32>,
    fill:Fill,r:Rule<(),Full>,prior:Cut<Full>,test:spec_fn(State)->bool)
    requires forall|i:int|0<=i<l.len() && (#[trigger]l[i]).1>0 ==> coded(l[i].0)==project(word(l[i].0)),
    ensures ({let f=tester(fill,r,prior,test);let sim=stopped_public_law::yes(l,|a:T|f(cut((),coarse(fill,r,prior),coded(a))));
        let actual=accepts(l,word,r,prior,test);let bad=errors(l,word,fill,r,prior);
        actual<=weight(l) && bad<=weight(l) && actual<=sim+bad && sim<=actual+bad}),decreases l.len(),
{
    if l.len()>0 {let p=l.drop_last();let (a,w)=l.last();assert(l[l.len()-1]==(a,w));
        assert forall|i:int|0<=i<p.len() && (#[trigger]p[i]).1>0 implies coded(p[i].0)==project(word(p[i].0)) by{assert(p[i]==l[i]);}
        counted(p,word,coded,fill,r,prior,test);honest(fill,r,prior,word(a));
        let pa=native_vote(r,prior,test,word(a));let hit=first(fill,r,prior,word(a)).is_some();
        let pb=tester(fill,r,prior,test)(cut((),coarse(fill,r,prior),coded(a)));
        assert(w==0 || hit || pa==pb);
        let f=tester(fill,r,prior,test);
        one(l,|a:T|f(cut((),coarse(fill,r,prior),coded(a))));
        one(l,|a:T|native_vote(r,prior,test,word(a)));
        one(l,|a:T|first(fill,r,prior,word(a)).is_some());
        if w==0{}else if hit {}else if pa {}else{}
    }
}
}
}
