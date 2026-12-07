//! Candidate-word work on the complete stopped candidate's original experiment.
use vstd::prelude::*;
use confined_boundary::{effects::Hash,noise_nk::Primitives};
use roster::{noise,probability::Population,product::rows,traffic,workers as w};
use crate::{actors,complete as c,decoding,designation as des,dispatch_population as pop,
    dynamic as x,dynamic_emission as d,frame_backend as fb,handles,hybrid as h,
    joint_law as l,exhaustion as ex,lazy_bank as b,public_charge as boot,setup as outer,stops as f};
verus! {
// The original worker uses ? after its context draw, before calling the coordinate draw.
pub open spec fn worker(p:Population,x:f::Words,y:f::Words)->nat{
    ex::used(l::bound(p),x)+if l::first(l::bound(p),x).is_some(){ex::used(rows::width(p),y)}else{0nat}
}
pub proof fn context_exhausted(p:Population,x:f::Words,y:f::Words)
    ensures worker(p,x,y)<=x.len()+y.len(),
        l::first(l::bound(p),x).is_none() ==> worker(p,x,y)==x.len(),
{ex::counts(l::bound(p),x);ex::counts(rows::width(p),y);}

pub open spec fn price(ws:w::Workers,t:f::Tape,n:nat)->nat decreases n{
    if n==0{0}else{let i=(n-1) as nat;
        price(ws,t,i)+if i<ws.len() && i<t.len(){worker(ws[i as int].law,t[i as int].0,t[i as int].1)}else{0nat}}
}
proof fn monotone(ws:w::Workers,t:f::Tape,n:nat,m:nat)
    requires n<=m,ensures price(ws,t,n)<=price(ws,t,m),decreases m,
{if n<m{monotone(ws,t,n,(m-1) as nat);}}
pub enum Column {Used,Eager,Saved}
pub open spec fn cost<N:noise::Primitives,D:Hash,P:Primitives>(s:h::Roster,t:f::Tape,p:d::Platform<P>,
    permits:Seq<fb::Permit>,z:d::Policy,fuel:nat,col:Column)->nat{
    let ws=h::laws(s);let cache=b::run::<N,D,P>(s,t,b::empty(),p,d::start(p,permits),z,fuel).1;
    let n=b::examined(cache);
    let full=b::examined(b::limit(ws,t,s.len()));
    let used=price(ws,t,n);let eager=price(ws,t,full);
    match col{Column::Used=>used,Column::Eager=>eager,Column::Saved=>(eager-used) as nat}
}
proof fn high_bound<N:noise::Primitives,D:Hash,P:Primitives>(s:h::Roster,t:f::Tape,p:d::Platform<P>,
    u:d::State,z:d::Policy,fuel:nat,n:nat)
    requires n<=s.len(),ensures b::high::<N,D,P>(s,t,p,u,z,fuel,n)<=s.len(),decreases fuel,
{
    if fuel>0{if let Some((b,sg,act))=d::turn(p,z,u){
        let m=d::chosen(z,p,u,sg,act);
        high_bound::<N,D,P>(s,t,p,d::apply::<D,P>(handles::bank::<N>(s,t),p,u,b,sg,act,m),z,(fuel-1) as nat,b::requested(s,m,n));
    }}
}
pub proof fn reached<N:noise::Primitives,D:Hash,P:Primitives>(s:h::Roster,t:f::Tape,p:d::Platform<P>,
    permits:Seq<fb::Permit>,z:d::Policy,fuel:nat)
    ensures ({
        let high=b::high::<N,D,P>(s,t,p,d::start(p,permits),z,fuel,0);let ws=h::laws(s);
        let used=cost::<N,D,P>(s,t,p,permits,z,fuel,Column::Used);
        &&& used==price(ws,t,b::examined(b::limit(ws,t,high)))
        &&& high==0 ==> used==0
        &&& used+cost::<N,D,P>(s,t,p,permits,z,fuel,Column::Saved)==cost::<N,D,P>(s,t,p,permits,z,fuel,Column::Eager)
    }),
{
    let u=d::start(p,permits);let ws=h::laws(s);let prefix=handles::prefix(ws,t,0);
    assert(prefix.take(0) =~= seq![]);
    b::work::<N,D,P>(s,t,b::empty(),p,u,z,fuel,0);
    high_bound::<N,D,P>(s,t,p,u,z,fuel,0);
    let high=b::high::<N,D,P>(s,t,p,u,z,fuel,0);
    monotone(ws,t,b::examined(b::limit(ws,t,high)),b::examined(b::limit(ws,t,s.len())));
}
pub open spec fn report_words(m:Seq<ex::Mark>)->nat decreases m.len(){
    if m.len()==0{0}else{m[0].consumed+report_words(m.skip(1))}
}
proof fn prepend(mark:ex::Mark,rest:Seq<ex::Mark>)
    ensures report_words(seq![mark]+rest)==mark.consumed+report_words(rest),
{assert((seq![mark]+rest).skip(1) =~= rest);}
proof fn native_scan(ws:w::Workers,t:f::Tape,i:nat,end:nat)
    requires i<=end<=ws.len(),end<=t.len(),
        forall|k:int|i<=k<end-1 ==> #[trigger] f::pass(ws[k].law,t[k].0,t[k].1),
    ensures price(ws,t,i)+report_words(ex::scan(ws.take(end as int),t,i).seen)==price(ws,t,end),
    decreases end-i,
{
    let sub=ws.take(end as int);
    if i<end{
        let p=ws[i as int].law;let (x,y)=t[i as int];assert(sub[i as int]==ws[i as int]);
        let c=ex::mark(ex::Side::Context,l::bound(p),x);let k=ex::mark(ex::Side::Key,rows::width(p),y);
        assert(price(ws,t,i+1)==price(ws,t,i)+worker(p,x,y));
        if c.accepted && k.accepted{
            let rest=ex::scan(sub,t,i+1);native_scan(ws,t,i+1,end);
            prepend(k,rest.seen);prepend(c,seq![k]+rest.seen);
        }else{
            if i+1<end{assert(f::pass(p,x,y));}
            assert(i+1==end);assert(report_words(seq![k])==k.consumed) by {reveal_with_fuel(report_words,2);}
            if c.accepted{prepend(c,seq![k]);}else{reveal_with_fuel(report_words,2);}
        }
    }
}
// drive's executable reports come from the stock draw via first-success index or exhaustion.
pub proof fn physical_words<N:noise::Primitives,D:Hash,P:Primitives>(s:h::Roster,t:f::Tape,p:d::Platform<P>,
    permits:Seq<fb::Permit>,z:d::Policy,fuel:nat)
    requires t.len()==s.len(),
    ensures ({
        let ws=h::laws(s);let high=b::high::<N,D,P>(s,t,p,d::start(p,permits),z,fuel,0);
        let n=b::examined(b::limit(ws,t,high));let reports=ex::scan(ws.take(n as int),t,0).seen;
        cost::<N,D,P>(s,t,p,permits,z,fuel,Column::Used)==report_words(reports)
    }),
{
    let ws=h::laws(s);handles::width(s);handles::picked(ws,t,0);reached::<N,D,P>(s,t,p,permits,z,fuel);
    let u=d::start(p,permits);let high=b::high::<N,D,P>(s,t,p,u,z,fuel,0);
    high_bound::<N,D,P>(s,t,p,u,z,fuel,0);
    let n=b::examined(b::limit(ws,t,high));let pre=handles::prefix(ws,t,0);
    assert forall|k:int|0<=k<n-1 implies #[trigger] f::pass(ws[k].law,t[k].0,t[k].1) by{
        assert(k<pre.len());assert(pre[k]==crate::decoding::pick(ws[k].law,t[k].0,t[k].1));
    }
    native_scan(ws,t,0,n);
}
pub open spec fn attempts(plan:l::Plans,n:nat)->nat decreases n{
    if n==0{0}else{let i=(n-1) as nat;attempts(plan,i)+plan(i).context.attempts+plan(i).key.attempts}
}
pub open spec fn lengths(t:f::Tape,plan:l::Plans)->bool{
    forall|j:int|0<=j<t.len() ==> #[trigger] t[j].0.len()==plan(j as nat).context.attempts && t[j].1.len()==plan(j as nat).key.attempts
}
proof fn cap(ws:w::Workers,t:f::Tape,plan:l::Plans,n:nat)
    requires lengths(t,plan),ensures price(ws,t,n)<=attempts(plan,n),decreases n,
{
    if n>0{let i=(n-1) as nat;cap(ws,t,plan,i);
        if i<ws.len() && i<t.len(){context_exhausted(ws[i as int].law,t[i as int].0,t[i as int].1);}
    }
}
pub proof fn budget<N:noise::Primitives,D:Hash,P:Primitives>(s:h::Roster,t:f::Tape,p:d::Platform<P>,
    permits:Seq<fb::Permit>,z:d::Policy,fuel:nat,plan:l::Plans)
    requires lengths(t,plan),
    ensures ({let high=b::high::<N,D,P>(s,t,p,d::start(p,permits),z,fuel,0);
        cost::<N,D,P>(s,t,p,permits,z,fuel,Column::Used)<=attempts(plan,b::examined(b::limit(h::laws(s),t,high))) }),
{
    reached::<N,D,P>(s,t,p,permits,z,fuel);
    let high=b::high::<N,D,P>(s,t,p,d::start(p,permits),z,fuel,0);
    cap(h::laws(s),t,plan,b::examined(b::limit(h::laws(s),t,high)));
}
pub open spec fn sample<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y>(v:c::Case<S,K,T,L,R,Y>,p:d::Platform<P>,z:d::Policy,col:Column)->nat{
    f::tally(h::laws(v.roster),v.plan,|_:bool,t:f::Tape|cost::<N,D,P>(v.roster,t,p,v.tape,z,v.fuel,col))
}
proof fn ticket<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y>(v:c::Case<S,K,T,L,R,Y>,p:d::Platform<P>,z:d::Policy)
    ensures sample::<N,D,P,_,_,_,_,_,_>(v,p,z,Column::Eager)==sample::<N,D,P,_,_,_,_,_,_>(v,p,z,Column::Used)+sample::<N,D,P,_,_,_,_,_,_>(v,p,z,Column::Saved),
{
    let score=|col:Column| (|_:bool,t:f::Tape|cost::<N,D,P>(v.roster,t,p,v.tape,z,v.fuel,col));
    let a=score(Column::Eager);let b=score(Column::Used);let c=score(Column::Saved);
    assert forall|ok:bool,t:f::Tape| #[trigger] a(ok,t)==b(ok,t)+c(ok,t) by{reached::<N,D,P>(v.roster,t,p,v.tape,z,v.fuel);}
    decoding::add(h::laws(v.roster),v.plan,a,b,c);
}
proof fn coins<C>(rows:Seq<des::Law<C>>,pre:Seq<C>,a:spec_fn(Seq<C>)->nat,b:spec_fn(Seq<C>)->nat,c:spec_fn(Seq<C>)->nat)
    requires forall|s:Seq<C>| #[trigger] a(s)==b(s)+c(s),
    ensures des::integrate(rows,pre,a)==des::integrate(rows,pre,b)+des::integrate(rows,pre,c),
    decreases rows.len(),if rows.len()==0{0nat}else{rows[0].len()},
{
    if rows.len()>0 && rows[0].len()>0{
        let row=rows[0];let(x,w)=row.last();let tail=rows.skip(1);let next=pre.push(x);
        coins(rows.update(0,row.drop_last()),pre,a,b,c);coins(tail,next,a,b,c);
        assert(w*des::integrate(tail,next,a)==w*des::integrate(tail,next,b)+w*des::integrate(tail,next,c)) by(nonlinear_arith)
            requires des::integrate(tail,next,a)==des::integrate(tail,next,b)+des::integrate(tail,next,c);
    }
}
pub open spec fn setup_cost<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y>(s:c::Setup<S,K,T,L,R,Y>,p:c::Params<P>,choice:c::Choice,z:d::Policy,col:Column)->nat{
    match s{c::Setup::Stopped(_)=>0,c::Setup::Live(v)=>des::integrate(p.coins,seq![],|cs:Seq<x::Bytes>|sample::<N,D,P,_,_,_,_,_,_>(v,c::active(p,choice,cs),z,col))}
}
pub proof fn atom<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y>(s:c::Setup<S,K,T,L,R,Y>,p:c::Params<P>,choice:c::Choice,z:d::Policy)
    ensures setup_cost::<N,D,P,_,_,_,_,_,_>(s,p,choice,z,Column::Eager)==setup_cost::<N,D,P,_,_,_,_,_,_>(s,p,choice,z,Column::Used)+setup_cost::<N,D,P,_,_,_,_,_,_>(s,p,choice,z,Column::Saved),
{
    if let c::Setup::Live(v)=s{
        let score=|col:Column| (|cs:Seq<x::Bytes>|sample::<N,D,P,_,_,_,_,_,_>(v,c::active(p,choice,cs),z,col));
        let a=score(Column::Eager);let b=score(Column::Used);let c=score(Column::Saved);
        assert forall|cs:Seq<x::Bytes>| #[trigger] a(cs)==b(cs)+c(cs) by{ticket::<N,D,P,_,_,_,_,_,_>(v,c::active(p,choice,cs),z);}
        coins(p.coins,seq![],a,b,c);
    }
}
proof fn gather<U>(rows:outer::Law<U>,copies:spec_fn(U,nat)->nat,a:spec_fn(U)->nat,b:spec_fn(U)->nat,c:spec_fn(U)->nat)
    requires forall|u:U| #[trigger] a(u)==b(u)+c(u),
    ensures outer::sum(rows,|u:U,w:nat|copies(u,w)*a(u))==outer::sum(rows,|u:U,w:nat|copies(u,w)*b(u))+outer::sum(rows,|u:U,w:nat|copies(u,w)*c(u)),
    decreases rows.len(),
{
    if rows.len()>0{let(u,w)=rows.last();gather(rows.drop_last(),copies,a,b,c);
        assert(copies(u,w)*a(u)==copies(u,w)*b(u)+copies(u,w)*c(u)) by(nonlinear_arith) requires a(u)==b(u)+c(u);}
}
pub open spec fn total<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y,U,Seed>(rows:outer::Law<(U,Seed)>,
    make:spec_fn(U)->(c::Setup<S,K,T,L,R,Y>,c::Params<P>),prefix:spec_fn(U)->actors::Full,api:boot::Interface<Seed,Y,L>,
    choice:c::Choice,z:d::Policy,d:nat,common:nat,col:Column)->nat{
    let get=pop::mixture::<N,D,_,_,_,_,_,_,_,_,_>(make,prefix,api,choice,z,d);
    outer::sum(rows,|u:(U,Seed),w:nat|{let(s,p)=make(u.0);outer::copies(w,common,get(u).tapes)*setup_cost::<N,D,P,_,_,_,_,_,_>(boot::configured(s,prefix(u.0),u.1,api),p,choice,z,col)})
}
pub proof fn application<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y,U,Seed>(rows:outer::Law<(U,Seed)>,
    make:spec_fn(U)->(c::Setup<S,K,T,L,R,Y>,c::Params<P>),prefix:spec_fn(U)->actors::Full,api:boot::Interface<Seed,Y,L>,
    choice:c::Choice,z:d::Policy,d:nat,common:nat)
    requires d>0,outer::balanced(rows,c::law_counts::<N,D,_,_,_,_,_,_,_,_,_>(make,prefix,api,choice,d),common),
        forall|j:int|0<=j<rows.len() && (#[trigger] rows[j]).1>0 ==> {
            let u=rows[j].0;let(s,p)=make(u.0);match boot::configured(s,prefix(u.0),u.1,api){c::Setup::Live(v)=>c::priced::<N,D,_,_,_,_,_,_,_>(v,p,choice,d),_=>true}},
    ensures ({
        let get=pop::mixture::<N,D,_,_,_,_,_,_,_,_,_>(make,prefix,api,choice,z,d);
        let k=|col:Column|total::<N,D,_,_,_,_,_,_,_,_,_>(rows,make,prefix,api,choice,z,d,common,col);
        &&& outer::mix(rows,common,get,|v:outer::Counts|v.tapes)==common*outer::weight(rows)
        &&& d*traffic::dist(outer::mix(rows,common,get,|v:outer::Counts|v.real),outer::mix(rows,common,get,|v:outer::Counts|v.ideal))<=outer::mix(rows,common,get,|v:outer::Counts|v.fee)
        &&& k(Column::Eager)==k(Column::Used)+k(Column::Saved)
    }),
{
    pop::application::<N,D,_,_,_,_,_,_,_,_,_>(rows,make,prefix,api,choice,z,d,common);
    let get=pop::mixture::<N,D,_,_,_,_,_,_,_,_,_>(make,prefix,api,choice,z,d);
    let cp=|u:(U,Seed),w:nat|outer::copies(w,common,get(u).tapes);
    let score=|col:Column| (|u:(U,Seed)|{let(s,p)=make(u.0);setup_cost::<N,D,P,_,_,_,_,_,_>(boot::configured(s,prefix(u.0),u.1,api),p,choice,z,col)});
    let a=score(Column::Eager);let b=score(Column::Used);let c=score(Column::Saved);
    assert forall|u:(U,Seed)| #[trigger] a(u)==b(u)+c(u) by{
        let(s,p)=make(u.0);atom::<N,D,P,_,_,_,_,_,_>(boot::configured(s,prefix(u.0),u.1,api),p,choice,z);
    }
    gather(rows,cp,a,b,c);
    assert forall|col:Column| #[trigger] total::<N,D,_,_,_,_,_,_,_,_,_>(rows,make,prefix,api,choice,z,d,common,col)==outer::sum(rows,|u:(U,Seed),w:nat|cp(u,w)*score(col)(u)) by {
        assert((|u:(U,Seed),w:nat|{let(s,p)=make(u.0);outer::copies(w,common,get(u).tapes)*setup_cost::<N,D,P,_,_,_,_,_,_>(boot::configured(s,prefix(u.0),u.1,api),p,choice,z,col)}) =~=
                (|u:(U,Seed),w:nat|cp(u,w)*score(col)(u)));
    }
    let tot=|col:Column|total::<N,D,_,_,_,_,_,_,_,_,_>(rows,make,prefix,api,choice,z,d,common,col);
    assert(tot(Column::Eager)==outer::sum(rows,|u:(U,Seed),w:nat|cp(u,w)*a(u)));
    assert(tot(Column::Used)==outer::sum(rows,|u:(U,Seed),w:nat|cp(u,w)*b(u)));
    assert(tot(Column::Saved)==outer::sum(rows,|u:(U,Seed),w:nat|cp(u,w)*c(u)));
}
}
