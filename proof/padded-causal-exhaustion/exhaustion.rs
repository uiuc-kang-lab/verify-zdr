//! The first exhausted coordinate of the stock bounded retry selector.
use vstd::prelude::*;
use crate::{application as a,factor,joint_law as law,sampler,selector,stops,workers as w};
use roster::product::rows;
verus! {
#[derive(Clone,Copy,PartialEq,Eq)]
pub enum Side {Context,Key}
#[derive(Clone,Copy,PartialEq,Eq)]
pub enum End {Complete,Exhausted,Missing}
pub struct Mark {pub side:Side,pub consumed:nat,pub accepted:bool}
pub struct Cut {pub seen:Seq<Mark>,pub end:End}
pub open spec fn used(bound:nat,t:Seq<nat>)->nat decreases t.len(){
    if t.len()==0{0}else if t[0]<bound{1}else{1+used(bound,t.skip(1))}
}
pub open spec fn mark(s:Side,b:nat,t:Seq<nat>)->Mark{
    Mark{side:s,consumed:used(b,t),accepted:law::first(b,t).is_some()}
}
pub open spec fn push(m:Mark,k:Cut)->Cut{Cut{seen:seq![m]+k.seen,end:k.end}}
pub open spec fn stop(m:Mark)->Cut{Cut{seen:seq![m],end:End::Exhausted}}
pub open spec fn scan(ws:w::Workers,t:stops::Tape,i:nat)->Cut decreases ws.len()-i{
    if i>=ws.len(){Cut{seen:seq![],end:End::Complete}}
    else if i>=t.len(){Cut{seen:seq![],end:End::Missing}}else{
        let p=ws[i as int].law;let (x,y)=t[i as int];
        let c=mark(Side::Context,law::bound(p),x);
        if !c.accepted{stop(c)}else{
            let k=mark(Side::Key,rows::width(p),y);
            if !k.accepted{push(c,stop(k))}else{push(c,push(k,scan(ws,t,i+1)))}
        }
    }
}
pub proof fn counts(bound:nat,t:Seq<nat>)
    ensures used(bound,t)<=t.len(),law::first(bound,t).is_none() ==> used(bound,t)==t.len(),
    decreases t.len(),
{if t.len()>0{counts(bound,t.skip(1));}}
pub proof fn hit(bound:nat,t:Seq<nat>,j:nat)
    requires j<t.len(),t[j as int]<bound,forall|i:int|0<=i<j ==> #[trigger] t[i]>=bound,
    ensures used(bound,t)==j+1,
    decreases j,
{
    if j>0{
        assert(t[0]>=bound);let tail=t.skip(1);
        assert forall|i:int|0<=i<j-1 implies #[trigger] tail[i]>=bound by{assert(tail[i]==t[i+1]);}
        hit(bound,tail,(j-1) as nat);
    }
}
// A completed successful coordinate can have entirely different unvisited words.
// For an exhausted coordinate the entire configured attempts block has been read.
pub open spec fn same_used(b:nat,x:Seq<nat>,y:Seq<nat>)->bool{
    let n=used(b,x);
    n<=y.len() && x.take(n as int)==y.take(n as int) && (law::first(b,x).is_none() ==> y.len()==n)
}
pub proof fn local(s:Side,b:nat,x:Seq<nat>,y:Seq<nat>)
    requires same_used(b,x,y),ensures mark(s,b,x)==mark(s,b,y),
    decreases x.len(),
{
    counts(b,x);
    if x.len()>0{
        assert(used(b,x)>0);assert(x[0]==x.take(used(b,x) as int)[0]);assert(y[0]==y.take(used(b,x) as int)[0]);
        if x[0]>=b{
            let a=x.skip(1);let d=y.skip(1);let n=used(b,a);
            assert(a.take(n as int) =~= x.take(used(b,x) as int).skip(1));
            assert(d.take(n as int) =~= y.take(used(b,x) as int).skip(1));
            local(s,b,a,d);
        }
    }
}
pub open spec fn agrees(ws:w::Workers,x:stops::Tape,y:stops::Tape,i:nat)->bool decreases ws.len()-i{
    if i>=ws.len(){true}else if i>=x.len(){i>=y.len()}else{
        let p=ws[i as int].law;let m=law::bound(p);let k=rows::width(p);let (a,b)=x[i as int];
        &&& i<y.len() && same_used(m,a,y[i as int].0)
        &&& law::first(m,a).is_some() ==> same_used(k,b,y[i as int].1) && (law::first(k,b).is_some() ==> agrees(ws,x,y,i+1))
    }
}
pub proof fn causal(ws:w::Workers,x:stops::Tape,y:stops::Tape,i:nat)
    requires agrees(ws,x,y,i),ensures scan(ws,x,i)==scan(ws,y,i),
    decreases ws.len()-i,
{
    if i<ws.len() && i<x.len(){
        let p=ws[i as int].law;let m=law::bound(p);let k=rows::width(p);
        local(Side::Context,m,x[i as int].0,y[i as int].0);
        if law::first(m,x[i as int].0).is_some(){
            local(Side::Key,k,x[i as int].1,y[i as int].1);
            if law::first(k,x[i as int].1).is_some(){causal(ws,x,y,i+1);}
        }
    }
}
pub open spec fn passed(ws:w::Workers,t:stops::Tape,i:nat)->bool decreases ws.len()-i{
    i>=ws.len() || (i<t.len() && stops::pass(ws[i as int].law,t[i as int].0,t[i as int].1) && passed(ws,t,i+1))
}
pub proof fn classified(ws:w::Workers,t:stops::Tape,i:nat)
    requires t.len()==ws.len(),ensures scan(ws,t,i).end!=End::Missing,
        (scan(ws,t,i).end==End::Complete)==passed(ws,t,i),
        scan(ws,t,i).end==End::Exhausted ==> scan(ws,t,i).seen.len()>0 && !scan(ws,t,i).seen.last().accepted &&
            forall|j:int|0<=j<scan(ws,t,i).seen.len()-1 ==> #[trigger] scan(ws,t,i).seen[j].accepted,
    decreases ws.len()-i,
{
    if i<ws.len(){
        let p=ws[i as int].law;let(a,b)=t[i as int];
        if stops::pass(p,a,b){classified(ws,t,i+1);let rest=scan(ws,t,i+1);
            assert forall|j:int| 0<=j<scan(ws,t,i).seen.len()-1 && scan(ws,t,i).end==End::Exhausted implies
                #[trigger] scan(ws,t,i).seen[j].accepted by{
                    if j>=2{assert(scan(ws,t,i).seen[j]==rest.seen[j-2]);}
                }
        }
    }
}
pub struct Input {pub weights:Vec<Vec<u8>>,pub context:Vec<Vec<u8>>,pub limit:Vec<Vec<u8>>,pub keys:Vec<Vec<u8>>}
#[derive(Clone,Copy)]
pub struct Report {pub side:Side,pub count:usize,pub accepted:bool}
impl Report { pub open spec fn mark(self)->Mark{Mark{side:self.side,consumed:self.count as nat,accepted:self.accepted}} }
pub open spec fn valid(ws:w::Workers,t:stops::Tape,inputs:Seq<Input>)->bool{
    &&& ws.len()==t.len() && inputs.len()==ws.len()
    &&& forall|i:int| 0<=i<inputs.len() ==> {
        let input=#[trigger] inputs[i];let p=ws[i].law;
        &&& selector::encoded(input.weights@,factor::contexts(p,p.contexts),input.context@)
        &&& selector::encoded(input.limit@,seq![(0nat,rows::width(p))],input.keys@)
        &&& t[i]==(selector::words(input.context@),selector::words(input.keys@))
    }
}
pub fn draw<X>(s:Side,weights:&[Vec<u8>],tape:&[Vec<u8>],Ghost(pop):Ghost<a::Law<X>>)->(m:Report)
    requires selector::encoded(weights@,pop,tape@),
    ensures m.mark()==mark(s,sampler::mass(pop),selector::words(tape@)),
{
    let result=selector::draw::<X>(weights,tape,Ghost(pop));
    let ghost b=sampler::mass(pop);let ghost t=selector::words(tape@);
    match result {
        Some((k,_))=>{proof{sampler::extent(pop,t[k as int]);hit(b,t,k as nat);}Report{side:s,count:k+1,accepted:true}},
        None=>{proof{counts(b,t);}Report{side:s,count:tape.len(),accepted:false}},
    }
}
pub open spec fn marks(reports:Seq<Report>)->Seq<Mark>{reports.map(|_:int,x:Report|x.mark())}
pub fn drive(inputs:&[Input],Ghost(ws):Ghost<w::Workers>,Ghost(t):Ghost<stops::Tape>)->(out:(Vec<Report>,End))
    requires valid(ws,t,inputs@),
    ensures scan(ws,t,0)==(Cut{seen:marks(out.0@),end:out.1}),
{
    let mut i=0usize;let mut reports:Vec<Report>=Vec::new();
    proof{assert(marks(reports@) =~= seq![]);assert(seq![]+scan(ws,t,0).seen =~= scan(ws,t,0).seen);}
    while i<inputs.len()
        invariant i<=inputs.len(),valid(ws,t,inputs@),scan(ws,t,0).end==scan(ws,t,i as nat).end,
            scan(ws,t,0).seen==marks(reports@)+scan(ws,t,i as nat).seen,
        decreases inputs.len()-i,
    {
        let input=&inputs[i];let ghost p=ws[i as int].law;let ghost prior=reports@;
        let c=draw::<nat>(Side::Context,&input.weights,&input.context,Ghost(factor::contexts(p,p.contexts)));
        reports.push(c);
        proof{assert(marks(reports@) =~= marks(prior).push(c.mark()));}
        if !c.accepted {proof{assert(marks(reports@) =~= scan(ws,t,0).seen);}return (reports,End::Exhausted);}
        let ghost bounds=seq![(0nat,rows::width(p))];
        proof{reveal_with_fuel(sampler::mass,2);assert(bounds.drop_last().len()==0);assert(bounds.last().1==rows::width(p));assert(sampler::mass(bounds.drop_last())==0);assert(sampler::mass(bounds)==rows::width(p));}
        let k=draw::<nat>(Side::Key,&input.limit,&input.keys,Ghost(bounds));
        proof{
            assert(k.mark()==mark(Side::Key,rows::width(p),t[i as int].1));
            assert(c.mark()==mark(Side::Context,law::bound(p),t[i as int].0));
            assert(scan(ws,t,i as nat)==if k.accepted {push(c.mark(),push(k.mark(),scan(ws,t,(i+1) as nat)))}else{push(c.mark(),stop(k.mark()))});
        }
        let ghost middle=reports@;reports.push(k);
        proof{assert(marks(reports@) =~= marks(middle).push(k.mark()));}
        if !k.accepted {proof{assert(marks(reports@) =~= marks(prior)+(seq![c.mark()]+seq![k.mark()]));assert(marks(reports@) =~= scan(ws,t,0).seen);}return (reports,End::Exhausted);}
        proof{let rest=scan(ws,t,(i+1) as nat).seen;assert(marks(reports@)+rest =~= marks(prior)+(seq![c.mark()]+(seq![k.mark()]+rest)));assert(marks(reports@)+rest =~= scan(ws,t,0).seen);}
        i+=1;
    }
    proof{assert(marks(reports@) =~= scan(ws,t,0).seen);}
    (reports,End::Complete)
}
}
