//! Count a stopped tape-level run with the original bounded coordinate enumerators.
use vstd::prelude::*;
use roster::{probability::Population,product::rows,workers as w};
use crate::{exhaustion as ex,factor,failed,joint_law as l,sampler,selector,stops as f};
verus! {
pub open spec fn pick(p:Population,x:f::Words,y:f::Words)->nat{
    factor::select_ticket(p,l::first(l::bound(p),x).unwrap(),l::first(rows::width(p),y).unwrap()).unwrap()
}
// Values at exhausted coordinates are unreachable in a successful vote.
pub open spec fn selected(ws:w::Workers,t:f::Tape)->w::Rows decreases ws.len(){
    if ws.len()==0 || t.len()==0{seq![]}else{
        let(x,y)=t.last();selected(ws.drop_last(),t.drop_last()).push(pick(ws.last().law,x,y))
    }
}
proof fn below(n:nat,t:f::Words)
    ensures l::first(n,t) matches Some(j) ==> j<n,decreases t.len(),
{if t.len()>0 && t[0]>=n{below(n,t.skip(1));}}
pub fn physical<'a>(inp:&'a ex::Input,Ghost(p):Ghost<Population>)->(out:Option<factor::Pick<'a>>)
    requires selector::encoded(inp.weights@,factor::contexts(p,p.contexts),inp.context@),
        selector::encoded(inp.limit@,seq![(0nat,rows::width(p))],inp.keys@),
    ensures ({
        let x=selector::words(inp.context@);let y=selector::words(inp.keys@);
        &&& out.is_some()==f::pass(p,x,y)
        &&& out matches Some(v) ==> v.context as nat*rows::width(p)+crate::wide::value(v.coordinate@)==pick(p,x,y)
    }),
{
    let result=selector::worker(&inp.weights,&inp.context,&inp.limit,&inp.keys,Ghost(p));
    proof {
        let x=selector::words(inp.context@);let y=selector::words(inp.keys@);
        below(l::bound(p),x);below(rows::width(p),y);
        if f::pass(p,x,y){sampler::extent(factor::contexts(p,p.contexts),l::first(l::bound(p),x).unwrap());}
    }result
}
pub open spec fn success(ws:w::Workers,test:w::Values)->f::Score{
    |ok:bool,t:f::Tape|if ok{test(selected(ws,t))}else{0nat}
}
proof fn zero(s:nat,k:nat,n:nat)
    ensures l::branches(s,k,n,|_:f::Words|0nat)==0,decreases k,n,
{
    if k>0 && n>0{
        let j=(n-1) as nat;zero(s,k,j);zero(s,(k-1) as nat,s);
        assert(l::prepend(|_:f::Words|0nat,j) =~= (|_:f::Words|0nat));
    }
}
proof fn appended(ws:w::Workers,t:f::Tape,w:w::Worker,x:f::Words,y:f::Words)
    ensures selected(ws.push(w),t.push((x,y)))==selected(ws,t).push(pick(w.law,x,y)),
{assert(ws.push(w).drop_last() =~= ws);assert(t.push((x,y)).drop_last() =~= t);}
pub proof fn pass_count(ws:w::Workers,plan:l::Plans,test:w::Values)
    ensures f::tally(ws,plan,success(ws,test))==l::product(ws,plan,test),decreases ws.len(),
{
    if ws.len()>0{
        let pre=ws.drop_last();let w=ws.last();let p=w.law;let q=plan((ws.len()-1) as nat);
        let score=success(ws,test);let tail=l::step(p,q,test);
        let a=f::step(p,q,score);let b=success(pre,tail);
        assert(pre.push(w) =~= ws);
        assert forall|ok:bool,t:f::Tape|t.len()==pre.len() && ok==ex::passed(pre,t,0) implies #[trigger] a(ok,t)==b(ok,t) by{
            let base=selected(pre,t);let f1=|j:nat|test(base.push(j));
            let inner=|c:nat|l::count(l::space(q.key),rows::width(p),q.key.attempts,|key:nat|f1(factor::select_ticket(p,c,key).unwrap()),0);
            let fs=f::context_score(p,q,score,ok,t);
            let want=if ok{l::ballot(l::bound(p),inner,0)}else{|_:f::Words|0nat};
            assert(fs =~= want) by{
                assert forall|x:f::Words|#[trigger] fs(x)==want(x) by{
                    let ka=f::key_score(p,score,ok,t,x);
                    if ok && l::first(l::bound(p),x).is_some(){
                        let c=l::first(l::bound(p),x).unwrap();let value=|key:nat|f1(factor::select_ticket(p,c,key).unwrap());
                        assert(ka =~= l::ballot(rows::width(p),value,0)) by{
                            assert forall|y:f::Words|#[trigger] ka(y)==l::ballot(rows::width(p),value,0)(y) by{appended(pre,t,w,x,y);}
                        }
                        assert(fs(x)==inner(c));
                    }else{
                        assert(ka =~= (|_:f::Words|0nat));
                        zero(l::space(q.key),q.key.attempts,l::space(q.key));assert(fs(x)==0);
                    }
                }
            }
            if ok{assert(tail(base)==l::count(l::space(q.context),l::bound(p),q.context.attempts,inner,0));}
            else{zero(l::space(q.context),q.context.attempts,l::space(q.context));}
        }
        failed::congruent(pre,plan,a,b);pass_count(pre,plan,tail);
    }
}
// Linearity for the same finite branch tree. No conditioning or resampling.
proof fn add_words(s:nat,k:nat,n:nat,f:spec_fn(f::Words)->nat,g:spec_fn(f::Words)->nat,h:spec_fn(f::Words)->nat)
    requires forall|t:f::Words|#[trigger] f(t)==g(t)+h(t),
    ensures l::branches(s,k,n,f)==l::branches(s,k,n,g)+l::branches(s,k,n,h),decreases k,n,
{
    if k>0 && n>0 {let j=(n-1) as nat;add_words(s,k,j,f,g,h);add_words(s,(k-1) as nat,s,l::prepend(f,j),l::prepend(g,j),l::prepend(h,j));}
}
pub proof fn add(ws:w::Workers,plan:l::Plans,f:f::Score,g:f::Score,h:f::Score)
    requires forall|ok:bool,t:f::Tape|#[trigger] f(ok,t)==g(ok,t)+h(ok,t),
    ensures f::tally(ws,plan,f)==f::tally(ws,plan,g)+f::tally(ws,plan,h),decreases ws.len(),
{
    if ws.len()>0{
        let p=ws.last().law;let q=plan((ws.len()-1) as nat);
        let x=f::step(p,q,f);let y=f::step(p,q,g);let z=f::step(p,q,h);
        assert forall|ok:bool,t:f::Tape|#[trigger] x(ok,t)==y(ok,t)+z(ok,t) by{
            let fs=f::context_score(p,q,f,ok,t);let gs=f::context_score(p,q,g,ok,t);let hs=f::context_score(p,q,h,ok,t);
            assert forall|u:f::Words|#[trigger] fs(u)==gs(u)+hs(u) by{
                add_words(l::space(q.key),q.key.attempts,l::space(q.key),f::key_score(p,f,ok,t,u),f::key_score(p,g,ok,t,u),f::key_score(p,h,ok,t,u));
            }
            add_words(l::space(q.context),q.context.attempts,l::space(q.context),fs,gs,hs);
        }
        add(ws.drop_last(),plan,x,y,z);
    }
}
pub open spec fn stopped(ws:w::Workers,yes:w::Values,no:spec_fn(f::Tape)->bool)->f::Score{
    |_:bool,t:f::Tape|if ex::passed(ws,t,0){yes(selected(ws,t))}else{w::value(no(t))}
}
pub proof fn tally(ws:w::Workers,plan:l::Plans,yes:w::Values,no:spec_fn(f::Tape)->bool)
    ensures f::tally(ws,plan,stopped(ws,yes,no))==l::product(ws,plan,yes)+f::tally(ws,plan,f::stops(no)),
{
    let pass=success(ws,yes);let stop=f::stops(no);let both=|ok:bool,t:f::Tape|pass(ok,t)+stop(ok,t);
    failed::congruent(ws,plan,stopped(ws,yes,no),both);add(ws,plan,both,pass,stop);pass_count(ws,plan,yes);
}
}
