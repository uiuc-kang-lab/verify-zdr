//! Online launches and addressed reads share one public history.
use crate::{noise,probability::Population,routing as r,traffic as t,two,workers as w};
use vstd::prelude::*;
verus! {
pub enum Action {NextLaunch,Read(r::Read),Stop}
pub enum Event {Launched(nat),Read(r::Read,r::Answer)}
pub type Log=Seq<Event>;
pub struct Host {pub choose:spec_fn(Log)->Action,pub vote:spec_fn(Log)->bool}
pub struct State {pub log:Log,pub cursors:Seq<r::Cursor>}
pub struct Cut {pub state:State,pub left:nat,pub waiting:bool}
pub open spec fn initial()->State {State{log:seq![],cursors:seq![]}}
pub open spec fn launch(s:State)->State {
    State{log:s.log.push(Event::Launched(s.cursors.len())),cursors:s.cursors.push(r::origin())}
}
pub open spec fn read(v:w::Views,s:State,q:r::Read)->State {
    let seen=v.take(s.cursors.len() as int);
    let a=r::answer(seen,s.cursors,q);
    State{log:s.log.push(Event::Read(q,a)),cursors:r::next(s.cursors,q,a)}
}
pub open spec fn walk(v:w::Views,s:State,p:Host,fuel:nat)->Cut decreases fuel {
    if fuel==0 {Cut{state:s,left:0,waiting:false}} else {
        match (p.choose)(s.log) {
            Action::Stop=>Cut{state:s,left:fuel,waiting:false},
            Action::Read(q)=>walk(v,read(v,s,q),p,(fuel-1) as nat),
            Action::NextLaunch=>if s.cursors.len()<v.len(){
                walk(v,launch(s),p,(fuel-1) as nat)
            }else{Cut{state:s,left:fuel,waiting:true}},
        }
    }
}
pub open spec fn reached(v:w::Views,p:Host,fuel:nat)->Cut {walk(v,initial(),p,fuel)}
pub open spec fn observer(p:Host,fuel:nat)->w::Test {
    |v:w::Views|(p.vote)(reached(v,p,fuel).state.log)
}
pub proof fn read_step(v:w::Views,s:State,q:r::Read)
    requires s.cursors.len()<=v.len(),r::valid(v.take(s.cursors.len() as int),s.cursors),
    ensures ({
        let n=read(v,s,q);let views=v.take(s.cursors.len() as int);
        &&& n.cursors.len()==s.cursors.len() && r::valid(views,n.cursors)
        &&& n.log==s.log.push(Event::Read(q,r::answer(views,s.cursors,q)))
        &&& q.budget>0 && q.address>=s.cursors.len() ==> n.cursors==s.cursors &&
            n.log.last()==Event::Read(q,r::Answer::MissingWorker)
        &&& forall|i:int|0<=i<s.cursors.len() && i!=q.address ==> n.cursors[i]==#[trigger] s.cursors[i]
    }),
{
    r::progress(v.take(s.cursors.len() as int),s.cursors,q);
}
pub proof fn launch_step(v:w::Views,s:State)
    requires s.cursors.len()<v.len(),r::valid(v.take(s.cursors.len() as int),s.cursors),
    ensures ({
        let n=launch(s);
        &&& n.cursors.len()==s.cursors.len()+1 && n.cursors.drop_last()==s.cursors && n.cursors.last()==r::origin()
        &&& r::valid(v.take(n.cursors.len() as int),n.cursors)
        &&& n.log==s.log.push(Event::Launched(s.cursors.len()))
    }),
{
    let l=s.cursors.len() as int;let q=launch(s).cursors;let all=v.take(l+1);
    assert(q.drop_last() =~= s.cursors);
    assert forall|i:int|0<=i<all.len() implies {
        let at=#[trigger] q[i];
        &&& at.phase<=5
        &&& if at.phase==5 {at.offset==0} else {
            match r::slot(all[i],at.phase) {r::Slot::Present(b)=>at.offset<=b.len(),_=>at.offset==0}
        }
    } by {
        if i<l {assert(s.cursors[i].phase<=5);assert(all[i]==v.take(l)[i]);}
        else {assert(i==l);assert(q[i]==r::origin());}
    }
}
pub proof fn valid_cut(v:w::Views,s:State,p:Host,fuel:nat)
    requires s.cursors.len()<=v.len(),r::valid(v.take(s.cursors.len() as int),s.cursors),
    ensures ({
        let c=walk(v,s,p,fuel);
        &&& s.cursors.len()<=c.state.cursors.len()<=v.len() && r::valid(v.take(c.state.cursors.len() as int),c.state.cursors)
        &&& s.log.is_prefix_of(c.state.log) && c.state.log.len()+c.left==s.log.len()+fuel
        &&& c.waiting ==> c.left>0 && c.state.cursors.len()==v.len() && (p.choose)(c.state.log)==Action::NextLaunch
    }),decreases fuel,
{
    if fuel>0 {
        match (p.choose)(s.log) {
            Action::Read(q)=>{
                read_step(v,s,q);let next=read(v,s,q);
                valid_cut(v,next,p,(fuel-1) as nat);
                assert(s.log.is_prefix_of(next.log));assert(s.log.is_prefix_of(walk(v,next,p,(fuel-1) as nat).state.log));
            },
            Action::NextLaunch if s.cursors.len()<v.len()=>{
                launch_step(v,s);let next=launch(s);
                valid_cut(v,next,p,(fuel-1) as nat);
                assert(s.log.is_prefix_of(next.log));assert(s.log.is_prefix_of(walk(v,next,p,(fuel-1) as nat).state.log));
            },_=>{},
        }
    }
}
/// Future backing views cannot answer an early read. If the short input
/// stopped at NextLaunch, replay resumes that same command and remaining fuel.
pub proof fn extension(v:w::Views,more:w::Views,s:State,p:Host,fuel:nat)
    requires v.is_prefix_of(more),s.cursors.len()<=v.len(),r::valid(v.take(s.cursors.len() as int),s.cursors),
    ensures ({
        let short=walk(v,s,p,fuel);let full=walk(more,s,p,fuel);
        &&& full==if short.waiting {walk(more,short.state,p,short.left)} else {short}
        &&& short.state.log.is_prefix_of(full.state.log)
    }),decreases fuel,
{
    if fuel>0 {
        match (p.choose)(s.log) {
            Action::Read(q)=>{
                read_step(v,s,q);
                assert(v.take(s.cursors.len() as int) =~= more.take(s.cursors.len() as int));
                extension(v,more,read(v,s,q),p,(fuel-1) as nat);
            },
            Action::NextLaunch if s.cursors.len()<v.len()=>{
                launch_step(v,s);extension(v,more,launch(s),p,(fuel-1) as nat);
            },
            Action::NextLaunch=>{
                assert(v.take(s.cursors.len() as int) =~= more.take(s.cursors.len() as int));
                valid_cut(more,s,p,fuel);
            },_=>{},
        }
    }
}
pub struct Source {pub law:Population,pub choose:spec_fn(Log)->two::Following}
pub type Sources=Seq<Source>;
pub open spec fn prepared(a:Source,p:Host,fuel:nat)->w::Worker {
    w::Worker{law:a.law,choose:|v:w::Views|(a.choose)(reached(v,p,fuel).state.log)}
}
pub open spec fn roster(s:Sources,p:Host,fuel:nat)->w::Workers {
    s.map(|_:int,a:Source|prepared(a,p,fuel))
}
pub struct Run {pub launched:w::Views,pub cut:Cut}
/// A worker's numerical view is generated only when the host is waiting
/// for that launch. Its policy receives the public log at that point.
pub open spec fn online<P:noise::Primitives>(s:Sources,u:w::Rows,p:Host,fuel:nat,b:bool)->Run
    decreases s.len(),
{
    if s.len()==0 {Run{launched:seq![],cut:reached(seq![],p,fuel)}} else {
        let prev=online::<P>(s.drop_last(),u.drop_last(),p,fuel,b);
        if prev.cut.waiting {
            let worker=s.last();let f=(worker.choose)(prev.cut.state.log);
            let v=two::project::<P>(two::start(worker.law,f),f.policies,u.last(),b);
            let launched=prev.launched.push(v);
            Run{launched,cut:walk(launched,prev.cut.state,p,prev.cut.left)}
        }else{prev}
    }
}
pub proof fn agrees<P:noise::Primitives>(s:Sources,u:w::Rows,p:Host,fuel:nat,b:bool)
    ensures ({
        let v=w::views::<P>(roster(s,p,fuel),u,b);let actual=online::<P>(s,u,p,fuel,b);
        &&& actual.cut==reached(v,p,fuel)
        &&& actual.launched==v.take(actual.cut.state.cursors.len() as int)
        &&& (p.vote)(actual.cut.state.log)==observer(p,fuel)(v)
    }),decreases s.len(),
{
    hide(two::project);hide(w::view);
    let init=initial();
    if s.len()==0 {
        let v=w::views::<P>(roster(s,p,fuel),u,b);
        assert(v =~= Seq::<two::View>::empty());valid_cut(v,init,p,fuel);
    } else {
        let sub=s.drop_last();let rows=u.drop_last();let prev=online::<P>(sub,rows,p,fuel,b);
        let ws=roster(s,p,fuel);let prior=roster(sub,p,fuel);let w=prepared(s.last(),p,fuel);
        assert(ws.drop_last() =~= prior);assert(ws.last()==w);
        let v=w::views::<P>(prior,rows,b);
        let nxt=w::view::<P>(w,v,u.last(),b);let more=v.push(nxt);
        assert(w::views::<P>(ws,u,b)==more) by {reveal(w::views);}
        agrees::<P>(sub,rows,p,fuel,b);
        valid_cut(v,init,p,fuel);assert(v.is_prefix_of(more));extension(v,more,init,p,fuel);
        let c=reached(v,p,fuel);
        if c.waiting {
            assert(prev.launched =~= v);
            reveal(w::view);
            valid_cut(more,init,p,fuel);
            assert(c.state.cursors.len()==v.len() && c.left>0 && (p.choose)(c.state.log)==Action::NextLaunch);
            let later=walk(more,launch(c.state),p,(c.left-1) as nat);
            launch_step(more,c.state);
            valid_cut(more,launch(c.state),p,(c.left-1) as nat);
            assert(later.state.cursors.len()==more.len());
            assert(more.take(later.state.cursors.len() as int) =~= more);
        } else {
            assert(more.take(c.state.cursors.len() as int) =~= v.take(c.state.cursors.len() as int));
        }
    }
}
pub open spec fn endpoint<P:noise::Primitives>(s:Sources,p:Host,fuel:nat,b:bool)->nat {
    w::integrate(roster(s,p,fuel),|u:w::Rows|w::value((p.vote)(online::<P>(s,u,p,fuel,b).cut.state.log)))
}
pub proof fn counted<P:noise::Primitives>(s:Sources,p:Host,fuel:nat,b:bool)
    ensures endpoint::<P>(s,p,fuel,b)==w::endpoint::<P>(roster(s,p,fuel),observer(p,fuel),b),
{
    hide(online);hide(roster);hide(w::integrate);hide(w::value);hide(w::views);
    let l=|u:w::Rows|w::value((p.vote)(online::<P>(s,u,p,fuel,b).cut.state.log));
    let r=|u:w::Rows|w::value(observer(p,fuel)(w::views::<P>(roster(s,p,fuel),u,b)));
    assert(l =~= r) by {
        assert forall|u:w::Rows|l(u)==#[trigger] r(u) by {agrees::<P>(s,u,p,fuel,b);}
    }
}
pub proof fn comparison<P:noise::Primitives>(s:Sources,p:Host,fuel:nat)
    requires w::good::<P>(roster(s,p,fuel)),
    ensures t::dist(two::scale()*endpoint::<P>(s,p,fuel,false),two::scale()*endpoint::<P>(s,p,fuel,true))
        <=w::cost::<P>(roster(s,p,fuel),observer(p,fuel)),
{
    hide(t::dist);hide(w::cost);hide(two::scale);hide(endpoint);hide(w::endpoint);
    w::comparison::<P>(roster(s,p,fuel),observer(p,fuel));
    counted::<P>(s,p,fuel,false);counted::<P>(s,p,fuel,true);
}
}
