pub mod feedback_comparison {
use super::*;
use feedback_reader::{Session,Feedback,Reply,visible,view,min,demand};
use literal_decoder::LiteralRule;
use literal_observation::{self as obs,Full};
use observer::{Row,Route};
use ring_driver::{Gate,Retained};
use schedule_loss::Cause;
use stopped_public_observer::{Item,Cut,Rule};
verus! {

pub open spec fn discrepancy(done:bool,a:Option<Item<Full>>,b:Option<Item<Full>>)->Option<Cause>{
    schedule_loss::unit(done,a,match b{Some(e)=>Some(obs::item(e)),None=>None},
        match b{Some(e)=>Some(e.token),None=>None})
}
pub proof fn exact(done:bool,a:Option<Item<Full>>,b:Option<Item<Full>>)
    requires b matches Some(x) ==> obs::allowed(x.token),
    ensures discrepancy(done,a,b).is_none()==(done || a==b),
{
    match (a,b) {
        (Some(x),Some(y))=>{if x.token==y.token && obs::item(x)==obs::item(y){assert(x==y);}},
        _=>{}
    }
}
pub proof fn lengths(a:Seq<u8>,b:Seq<u8>)
    requires a.len()<=52,b.len()<=52,
    ensures discrepancy(false,Some(fragment_driver::event(a)),Some(fragment_driver::event(b)))==
        if a.len()!=b.len(){Some(Cause::Label)}else if a!=b{Some(Cause::Payload)}else{None},
{
    let n=a.len() as u16;let m=b.len() as u16;
    native_receipt::unpack(0,1,0,1,n);native_receipt::unpack(0,1,0,1,m);
}
// The comparison window can contain any number of hidden commits, issues or foreign returns.
pub proof fn concatenate(h:Seq<Row>,s:Seq<Row>,r:Route)
    ensures physical_schedule::word(h+s,r)==physical_schedule::word(h,r)+physical_schedule::word(s,r),
    decreases s.len(),
{
    if s.len()==0 {assert(h+s =~= h);assert(physical_schedule::word(s,r).len()==0);}
    else{
        let p=s.drop_last();let last=s.last();concatenate(h,p,r);
        assert(p.push(last) =~= s);assert((h+p).push(last) =~= h+s);
        ring_driver::append(p,last,r);ring_driver::append(h+p,last,r);
        if let Some(x)=observer::selected(last.event,r) {
            assert((physical_schedule::word(h,r)+physical_schedule::word(p,r)).push(x) =~=
                   physical_schedule::word(h,r)+physical_schedule::word(p,r).push(x));
        }
    }
}
pub open spec fn first(s:Seq<Row>,r:Route)->Option<Item<Full>>{
    let w=physical_schedule::word(s,r);if w.len()==0{None}else{Some(w[0])}
}
pub proof fn window(h:Seq<Row>,s:Seq<Row>,r:Route,rule:Rule<(),Full>,base:Cut<Full>)
    requires observer::valid(h+s), physical_schedule::word(s,r).len()<=1,
    ensures physical_schedule::recovered(h+s,r,rule,base)==Some(
        view(rule,obs::literal((),rule,base,physical_schedule::word(h,r)),first(s,r))),
{
    concatenate(h,s,r);physical_schedule::read_only(h+s,r,rule,base);
    let w=physical_schedule::word(h,r);let extra=physical_schedule::word(s,r);
    if extra.len()==0{assert(w+extra =~= w);}
    else{assert((w+extra).drop_last() =~= w);assert((w+extra).last()==extra[0]);}
}
// The private comparison window is proof-only. It cannot choose the simulated cap, bytes or stop.
pub fn against<F:Feedback,R:LiteralRule>(a:&mut Session,g:&mut Retained<R>,policy:&F,out:&mut[u8;52],
    Ghost(h):Ghost<Seq<Row>>,Ghost(s):Ghost<Seq<Row>>,Ghost(base):Ghost<Cut<Full>>)->(reply:Reply)
    requires old(a).valid(),observer::valid(h+s),physical_schedule::word(s,old(a).addr()).len()<=1,
        old(g).state()==obs::literal((),old(g).rule(),base,physical_schedule::word(h,old(a).addr())),
    ensures final(a).valid(),final(g).rule()==old(g).rule(),
        reply==old(a).model_next(old(g).state().done(),policy.choice(old(g).state().seen).cap as nat),
        ({let model=visible(reply,old(a).wire(),old(a).offset());let actual=first(s,old(a).addr());
        let recovered=physical_schedule::recovered(h+s,old(a).addr(),old(g).rule(),base);
        let d=discrepancy(old(g).state().done(),actual,model);
        &&& recovered==Some(view(old(g).rule(),old(g).state(),actual))
        &&& d.is_none()==(old(g).state().done() || actual==model)
        &&& d.is_none() ==> recovered==Some(final(g).state())
            && policy.choice(recovered.unwrap().seen)==policy.choice(final(g).state().seen)
        &&& reply matches Reply::Data(n) ==> final(out)@.take(n as int)==model.unwrap().token.bytes}),
{
    let answer=a.next(g,policy,out);
    proof{
        let r=old(a).addr();window(h,s,r,old(g).rule(),base);
        let m=visible(answer,old(a).wire(),old(a).offset());
        if let Reply::Data(n)=answer{assert(n<=52);}
        exact(old(g).state().done(),first(s,r),m);
        if old(g).state().done() {
            if let Some(x)=first(s,r){assert(stopped_public_observer::step((),old(g).rule(),old(g).state(),x)==old(g).state());}
        }
    }
    answer
}
// Neither side must have the same hidden write grouping. Both call the original read publisher.
pub fn pair<F:Feedback,A:LiteralRule,B:LiteralRule>(a:&mut Session,b:&mut Session,ga:&mut Retained<A>,
    gb:&mut Retained<B>,policy:&F,oa:&mut[u8;52],ob:&mut[u8;52])->(p:(Reply,Reply))
    requires old(a).valid(),old(b).valid(),old(a).addr()==old(b).addr(),old(a).offset()==old(b).offset(),
        old(ga).state()==old(gb).state(),old(ga).rule()==old(gb).rule(),
    ensures final(a).valid(),final(b).valid(),
        ({let old_view=old(ga).state();let cap=policy.choice(old_view.seen).cap as nat;
            let at=old(a).offset();let x=visible(p.0,old(a).wire(),at);let y=visible(p.1,old(b).wire(),at);
            let n=min(demand(at),cap);
            &&& p.0==old(a).model_next(old_view.done(),cap) && p.1==old(b).model_next(old_view.done(),cap)
            &&& discrepancy(old_view.done(),x,y).is_none()==(old_view.done() || x==y)
            &&& (p.0 is Data && p.1 is Data) ==> {
                let j=p.0->Data_0;let k=p.1->Data_0;
                discrepancy(false,x,y)==if j!=k{Some(Cause::Label)}
                    else if final(oa)@.take(j as int)!=final(ob)@.take(k as int){Some(Cause::Payload)}else{None}
            }
            &&& x==y ==> final(ga).state()==final(gb).state() &&
                policy.choice(final(ga).state().seen)==policy.choice(final(gb).state().seen)
            &&& (!old_view.done() && at<52 && !old(a).ended() && !old(b).ended() &&
                    old(a).committed()>=at+n && old(b).committed()>=at+n && n>0) ==> {
                &&& p.0==Reply::Data(n as usize) && p.1==p.0
                &&& final(oa)@.take(n as int)==old(a).wire().subrange(at as int,at as int+n)
                &&& final(ob)@.take(n as int)==old(b).wire().subrange(at as int,at as int+n)
                &&& discrepancy(false,x,y)==if final(oa)@.take(n as int)==final(ob)@.take(n as int){None}else{Some(Cause::Payload)}
            }
        }),
{
    let x=a.next(ga,policy,oa);let y=b.next(gb,policy,ob);
    proof{
        let i=old(a).offset();let sa=visible(x,old(a).wire(),i);let sb=visible(y,old(b).wire(),i);
        if let Reply::Data(n)=y{assert(n<=52);}
        exact(old(ga).state().done(),sa,sb);
        if let (Reply::Data(j),Reply::Data(k))=(x,y){
            let u=old(a).wire().subrange(i as int,i+j);let v=old(b).wire().subrange(i as int,i+k);
            lengths(u,v);
        }
    }
    (x,y)
}
}
}
