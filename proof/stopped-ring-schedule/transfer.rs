pub mod ring_transfer {
use super::*;
use application_prefix::Word;
use literal_observation::{self as ob,Fill,Full,State};
use stopped_public_observer::{Cut,Rule,cut};
use crate::observer::{Route,Row};
use crate::{ring_driver as drv,schedule_loss as loss,bounded as ring};
verus! {
pub open spec fn pref<X>(a:Seq<X>,b:Seq<X>)->bool {a.len()<=b.len() && a==b.take(a.len() as int)}
proof fn extends<X>(a:Seq<X>,b:Seq<X>,i:int)
    requires pref(a,b),a.len()<=i<=b.len(), ensures pref(a,b.take(i)),
{assert(b.take(i).take(a.len() as int) =~=a);}
proof fn freeze(r:Rule<(),Full>,prior:Cut<Full>,a:Word<Full>,b:Word<Full>)
    requires pref(a,b),ob::literal((),r,prior,a).done(),
    ensures ob::literal((),r,prior,b)==ob::literal((),r,prior,a),
    decreases b.len()-a.len(),
{
    if b.len()==a.len(){assert(a =~= b);}
    else{assert(b.drop_last().take(a.len() as int) =~=a);freeze(r,prior,a,b.drop_last());}
}
proof fn horizon(fill:Fill,r:Rule<(),Full>,prior:Cut<Full>,a:Word<Full>,b:Word<Full>,m:Word<u32>,n:nat)
    requires pref(a,b),ob::literal((),r,prior,a).done(),
    ensures loss::first(fill,r,prior,a,m,n)==loss::first(fill,r,prior,b,m,n),
    decreases n,
{
    if n>0{
        let i=(n-1) as nat;horizon(fill,r,prior,a,b,m,i);
        if i<a.len(){
            assert(loss::head(a,i) =~=loss::head(b,i));assert(a[i as int]==b[i as int]);
        }else{
            let h=loss::head(b,i);
            if i<b.len(){extends(a,b,i as int);}
            freeze(r,prior,a,h);
        }
        assert(loss::local(fill,r,prior,a,m,i)==loss::local(fill,r,prior,b,m,i));
    }
}
proof fn past_end(fill:Fill,r:Rule<(),Full>,prior:Cut<Full>,a:Word<Full>,m:Word<u32>,n:nat)
    requires loss::extent(a,m)<=n,
    ensures loss::first(fill,r,prior,a,m,n)==loss::verdict(fill,r,prior,a,m),
    decreases n-loss::extent(a,m),
{
    if n>loss::extent(a,m){let i=(n-1) as nat;past_end(fill,r,prior,a,m,i);
        assert(loss::local(fill,r,prior,a,m,i).is_none());}
}
pub proof fn stopped(fill:Fill,r:Rule<(),Full>,prior:Cut<Full>,a:Word<Full>,b:Word<Full>,m:Word<u32>)
    requires pref(a,b),a==b || ob::literal((),r,prior,a).done(),
    ensures loss::verdict(fill,r,prior,a,m)==loss::verdict(fill,r,prior,b,m),
        ob::literal((),r,prior,a)==ob::literal((),r,prior,b),
{
    if a!=b{let n=loss::extent(b,m);horizon(fill,r,prior,a,b,m,n);
        past_end(fill,r,prior,a,m,n);freeze(r,prior,a,b);}
}
pub proof fn selected_prefix(rows:Seq<Row>,n:int,owner:Route)
    requires 0<=n<=rows.len(),
    ensures pref(drv::word(rows.take(n),owner),drv::word(rows,owner)),
    decreases rows.len()-n,
{
    if n==rows.len(){assert(rows.take(n) =~=rows);
        assert(drv::word(rows,owner).take(drv::word(rows,owner).len() as int) =~=drv::word(rows,owner));}
    else{
        let p=rows.drop_last();selected_prefix(p,n,owner);assert(p.take(n) =~=rows.take(n));
        assert(p.push(rows.last()) =~=rows);drv::append(p,rows.last(),owner);
        assert(drv::word(rows,owner).take(drv::word(rows.take(n),owner).len() as int) =~=drv::word(rows.take(n),owner));
    }
}
pub struct Ticket {pub report:drv::Report,pub view:Cut<Full>}
pub open spec fn emitted(t:Ticket,prior:Cut<Full>)->Word<Full>{t.view.seen.skip(prior.seen.len() as int)}
pub open spec fn qualifies(t:Ticket,rows:Seq<Row>,owner:Route,r:Rule<(),Full>,prior:Cut<Full>,
    rs:Seq<Route>,cap:spec_fn(Route)->nat,b:nat)->bool {
    let p=rows.take(t.report.taken as int);
    &&& drv::finished(t.report,rows,owner,r,prior,t.view) && observer::valid(rows)
    &&& drv::registered(p,rs) && ring::consumed(p)<=b
    &&& forall|i:int|0<=i<rs.len() ==> ring::backlog(observer::local(observer::labels(p),#[trigger] rs[i])).len()<=cap(rs[i])
}
pub proof fn ticket(t:Ticket,rows:Seq<Row>,owner:Route,r:Rule<(),Full>,prior:Cut<Full>,fill:Fill,
    m:Word<u32>,rs:Seq<Route>,cap:spec_fn(Route)->nat,b:nat)
    requires qualifies(t,rows,owner,r,prior,rs,cap,b),rs.no_duplicates(),
    ensures loss::verdict(fill,r,prior,emitted(t,prior),m)==loss::verdict(fill,r,prior,drv::word(rows,owner),m),
        t.view==ob::literal((),r,prior,drv::word(rows,owner)),
        t.report.copies<=2*b+ring::workspace(rs,cap),
{
    let i=t.report.taken as int;let p=rows.take(i);let a=drv::word(p,owner);let w=drv::word(rows,owner);
    selected_prefix(rows,i,owner);assert(emitted(t,prior) =~=a);
    if i==rows.len(){assert(p =~=rows);}
    stopped(fill,r,prior,a,w,m);
    drv::prefix_valid(rows,i);ring::protocol_input_budget(p,rs,cap,b);
}
proof fn congruence<T>(l:Law<T>,f:spec_fn(T)->bool,g:spec_fn(T)->bool)
    requires forall|i:int|0<=i<l.len() && (#[trigger] l[i]).1>0 ==> f(l[i].0)==g(l[i].0),
    ensures stopped_public_law::yes(l,f)==stopped_public_law::yes(l,g),decreases l.len(),
{
    if l.len()>0{
        let p=l.drop_last();let x=l.last();assert(x==l[l.len()-1]);
        assert forall|i:int|0<=i<p.len() && (#[trigger] p[i]).1>0 implies f(p[i].0)==g(p[i].0) by{assert(p[i]==l[i]);}
        congruence(p,f,g);loss::add_vote(l,f);loss::add_vote(l,g);
    }
}
proof fn average<T>(l:Law<T>,f:spec_fn(T)->nat,k:nat)
    requires forall|i:int|0<=i<l.len() && (#[trigger] l[i]).1>0 ==> f(l[i].0)<=k,
    ensures expectation(l,f)<=weight(l)*k,decreases l.len(),
{
    if l.len()>0{
        let p=l.drop_last();let (a,n)=l.last();assert(l[l.len()-1]==(a,n));
        assert forall|i:int|0<=i<p.len() && (#[trigger] p[i]).1>0 implies f(p[i].0)<=k by{assert(p[i]==l[i]);}
        average(p,f,k);
        assert(n*f(a)<=n*k && (weight(p)+n)*k==weight(p)*k+n*k) by(nonlinear_arith)
            requires n==0 || f(a)<=k;
    }else{assert(weight(l)*k==0) by(nonlinear_arith) requires weight(l)==0;}
}
proof fn equal_charge<T>(l:Law<T>,one:spec_fn(T)->Word<Full>,two:spec_fn(T)->Word<Full>,
    code:spec_fn(T)->Word<u32>,fill:Fill,r:Rule<(),Full>,prior:Cut<Full>,s:bool)
    requires forall|i:int|0<=i<l.len() && (#[trigger]l[i]).1>0 ==> {
        let x=l[i].0;loss::verdict(fill,r,prior,one(x),code(x))==loss::verdict(fill,r,prior,two(x),code(x))
    },
    ensures loss::charge(l,one,code,fill,r,prior,s)==loss::charge(l,two,code,fill,r,prior,s),
{
    let f=|x:T|match loss::verdict(fill,r,prior,one(x),code(x)){None=>false,Some(v)=>s==(v.cause!=loss::Cause::Payload)};
    let g=|x:T|match loss::verdict(fill,r,prior,two(x),code(x)){None=>false,Some(v)=>s==(v.cause!=loss::Cause::Payload)};
    assert(loss::charge(l,one,code,fill,r,prior,s)==stopped_public_law::yes(l,f));
    assert(loss::charge(l,two,code,fill,r,prior,s)==stopped_public_law::yes(l,g));
    congruence(l,f,g);
}
pub proof fn population<T>(l:Law<T>,source:spec_fn(T)->Seq<Row>,receipt:spec_fn(T)->Ticket,
    owner:Route,code:spec_fn(T)->Word<u32>,fill:Fill,r:Rule<(),Full>,prior:Cut<Full>,test:spec_fn(State)->bool,
    rs:Seq<Route>,cap:spec_fn(Route)->nat,b:nat)
    requires rs.no_duplicates(),
        forall|i:int|0<=i<l.len() && (#[trigger]l[i]).1>0 ==> qualifies(receipt(l[i].0),source(l[i].0),owner,r,prior,rs,cap,b),
    ensures ({
        let ring_word=|x:T|emitted(receipt(x),prior);let word=|x:T|drv::word(source(x),owner);
        let charged=loss::total(l,word,code,fill,r,prior);
        let verified=ob::tester(fill,r,prior,test);let model=stopped_public_law::yes(l,|x:T|verified(cut((),ob::coarse(fill,r,prior),code(x))));
        let votes=stopped_public_law::yes(l,|x:T|test(State{cut:receipt(x).view,missing:false}));
        &&& loss::charge(l,ring_word,code,fill,r,prior,true)==loss::charge(l,word,code,fill,r,prior,true)
        &&& loss::charge(l,ring_word,code,fill,r,prior,false)==loss::charge(l,word,code,fill,r,prior,false)
        &&& votes==physical_schedule::votes(l,source,owner,r,prior,test)
        &&& votes<=model+charged && model<=votes+charged && charged<=weight(l)
        &&& expectation(l,|a:T|receipt(a).report.copies as nat)<=weight(l)*(2*b+ring::workspace(rs,cap))
    }),decreases l.len(),
{
    let ring_word=|x:T|emitted(receipt(x),prior);let word=|x:T|drv::word(source(x),owner);
    let left=|x:T|test(State{cut:receipt(x).view,missing:false});
    assert forall|i:int|0<=i<l.len() && (#[trigger] l[i]).1>0 implies observer::valid(source(l[i].0)) by{}
    physical_schedule::realized(l,source,owner,r,prior,test);
    assert(word =~= (|a:T|physical_schedule::word(source(a),owner)));
    assert(ob::accepts(l,word,r,prior,test)==physical_schedule::votes(l,source,owner,r,prior,test));
    loss::counted(l,word,code,fill,r,prior,test);
    let e=|x:T|loss::verdict(fill,r,prior,ring_word(x),code(x));
    let f=|x:T|loss::verdict(fill,r,prior,word(x),code(x));
    assert forall|i:int|0<=i<l.len() && (#[trigger] l[i]).1>0 implies {
        let a=l[i].0;
        &&& e(a)==f(a) && left(a)==ob::native_vote(r,prior,test,word(a))
        &&& receipt(a).report.copies<=2*b+ring::workspace(rs,cap)
    } by {let a=l[i].0;ticket(receipt(a),source(a),owner,r,prior,fill,code(a),rs,cap,b);}
    congruence(l,left,|x:T|ob::native_vote(r,prior,test,word(x)));
    equal_charge(l,ring_word,word,code,fill,r,prior,true);
    equal_charge(l,ring_word,word,code,fill,r,prior,false);
    assert(stopped_public_law::yes(l,left)==ob::accepts(l,word,r,prior,test));
    assert(stopped_public_law::yes(l,left)==physical_schedule::votes(l,source,owner,r,prior,test));
    average(l,|a:T|receipt(a).report.copies as nat,2*b+ring::workspace(rs,cap));
}
}
}
