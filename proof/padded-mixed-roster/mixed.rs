//! A causal mixed roster pulled back to honest public views and original worker prices.
use vstd::prelude::*;
use roster::{noise,probability::Population,product::rows as r,traffic,two,workers as w};
verus! {

pub type Bytes=Seq<u8>;
pub enum Public { Honest(nat,two::View), Corrupt(nat,Bytes) }
pub type History=Seq<Public>;
pub enum Op { Local, Query }
pub type Trace=Seq<Op>;
pub struct Move {pub next:Bytes,pub out:Option<Bytes>,pub work:Trace}
pub struct Party {
    pub input:Bytes,
    pub authorize:spec_fn(Bytes,Bytes,History)->(Option<Bytes>,Trace),
    pub step:spec_fn(Bytes,Bytes,Option<Bytes>,History)->Move,
}
pub struct Context {
    pub corrupt:Map<nat,Party>, pub initial:Map<nat,Bytes>,
    pub select:spec_fn(History)->(Option<nat>,Trace),
    pub tail:nat,pub vote:spec_fn(History,Map<nat,Bytes>)->(bool,Trace),
}
pub struct Honest {pub id:nat,pub before:nat,pub law:Population,pub choose:spec_fn(History)->two::Following}
pub type Program=Seq<Honest>;
pub struct State {pub private:Map<nat,Bytes>,pub public:History,pub work:Trace}
pub open spec fn fresh(c:Context)->State {State{private:c.initial,public:seq![],work:seq![]}}
pub open spec fn fixed(c:Context,p:Program)->bool {
    &&& c.initial.dom()==c.corrupt.dom()
    &&& forall|i:int|0<=i<p.len() ==> !c.corrupt.contains_key(#[trigger] p[i].id)
    &&& forall|i:int,j:int|0<=i<j<p.len() ==> #[trigger] p[i].id!=#[trigger] p[j].id
}
pub open spec fn turn(c:Context,s:State)->State {
    let decision=(c.select)(s.public);let base=s.work+decision.1;
    match decision.0 {
        Some(id) if c.corrupt.contains_key(id) && s.private.contains_key(id)=>{
            let party=c.corrupt[id];let own=s.private[id];
            let auth=(party.authorize)(own,party.input,s.public);
            let action=(party.step)(own,party.input,auth.0,s.public);
            let public=match action.out {Some(data)=>s.public.push(Public::Corrupt(id,data)),None=>s.public};
            State{private:s.private.insert(id,action.next),public,
                work:base+auth.1+action.work}
        },
        _=>State{work:base,..s},
    }
}
// Distinct private states at unselected corrupt addresses have no effect on this
// action. The registered endpoint may also take a silent local step.
pub proof fn local(c:Context,a:State,b:State,id:nat)
    requires a.public==b.public,(c.select)(a.public).0==Some(id),c.corrupt.contains_key(id),
        a.private.contains_key(id),b.private.contains_key(id),a.private[id]==b.private[id],
    ensures turn(c,a).public==turn(c,b).public,
        turn(c,a).private[id]==turn(c,b).private[id],
        turn(c,a).work.skip(a.work.len() as int)==turn(c,b).work.skip(b.work.len() as int),
{
    let p=c.corrupt[id];let own=a.private[id];let auth=(p.authorize)(own,p.input,a.public);
    let next=(p.step)(own,p.input,auth.0,a.public);
    let emitted=(c.select)(a.public).1+auth.1+next.work;
    assert(turn(c,a).work.skip(a.work.len() as int) =~= emitted);
    assert(turn(c,b).work.skip(b.work.len() as int) =~= emitted);
}
pub open spec fn block(c:Context,s:State,n:nat)->State decreases n {
    if n==0 {s}else{turn(c,block(c,s,(n-1) as nat))}
}
pub open spec fn publish(s:State,id:nat,v:two::View)->State {
    State{public:s.public.push(Public::Honest(id,v)),..s}
}
pub open spec fn replay(c:Context,p:Program,h:w::Views)->State decreases p.len(){
    if p.len()==0 {fresh(c)}else{
        let a=p.last();let s=block(c,replay(c,p.drop_last(),h.drop_last()),a.before);
        publish(s,a.id,h.last())
    }
}
pub open spec fn before(c:Context,p:Program,a:Honest,h:w::Views)->State{
    block(c,replay(c,p,h),a.before)
}
pub open spec fn worker(c:Context,p:Program,a:Honest)->w::Worker{
    w::Worker{law:a.law,choose:|h:w::Views|(a.choose)(before(c,p,a,h).public)}
}
pub open spec fn honest(c:Context,p:Program)->w::Workers decreases p.len(){
    if p.len()==0{seq![]}else{
        let prev=p.drop_last();honest(c,prev).push(worker(c,prev,p.last()))
    }
}
pub open spec fn after(c:Context,p:Program,h:w::Views)->State { block(c,replay(c,p,h),c.tail) }
pub open spec fn tester(c:Context,p:Program)->w::Test {
    |h:w::Views|{let s=after(c,p,h);(c.vote)(s.public,s.private).0}
}

// An independently specified mixed execution. Honest steps use only the honest row
// for that registration; a corrupt turn has no game bit or honest-state argument.
pub open spec fn direct<N:noise::Primitives>(c:Context,p:Program,u:w::Rows,arm:bool)->State decreases p.len(){
    if p.len()==0{fresh(c)}else{
        let a=p.last();
        let s=block(c,direct::<N>(c,p.drop_last(),u.drop_last(),arm),a.before);
        let f=(a.choose)(s.public);
        let v=two::project::<N>(two::start(a.law,f),f.policies,u.last(),arm);
        publish(s,a.id,v)
    }
}
pub open spec fn bit<N:noise::Primitives>(c:Context,p:Program,u:w::Rows,arm:bool)->bool {
    let s=block(c,direct::<N>(c,p,u,arm),c.tail); (c.vote)(s.public,s.private).0
}
pub open spec fn count<N:noise::Primitives>(c:Context,p:Program,arm:bool)->nat{
    w::integrate(honest(c,p),|u:w::Rows|w::value(bit::<N>(c,p,u,arm)))
}
pub proof fn same<N:noise::Primitives>(c:Context,p:Program,u:w::Rows,arm:bool)
    ensures direct::<N>(c,p,u,arm)==replay(c,p,w::views::<N>(honest(c,p),u,arm)),
        bit::<N>(c,p,u,arm)==tester(c,p)(w::views::<N>(honest(c,p),u,arm)),
        honest(c,p).len()==p.len(),
    decreases p.len(),
{
    hide(two::project);hide(block);
    if p.len()>0{
        let prev=p.drop_last();let a=p.last();let w0=worker(c,prev,a);let ws=honest(c,prev);
        same::<N>(c,prev,u.drop_last(),arm);
        assert(ws.push(w0).drop_last() =~= ws);
        let h=w::views::<N>(ws,u.drop_last(),arm);
        let v=w::view::<N>(w0,h,u.last(),arm);
        assert(w::views::<N>(honest(c,p),u,arm)==h.push(v));
        assert(h.push(v).drop_last() =~= h);
    }
}
pub proof fn endpoint<N:noise::Primitives>(c:Context,p:Program,arm:bool)
    ensures count::<N>(c,p,arm)==w::endpoint::<N>(honest(c,p),tester(c,p),arm),
{
    let ws=honest(c,p);let t=tester(c,p);
    assert((|u:w::Rows|w::value(bit::<N>(c,p,u,arm))) =~= (|u:w::Rows|w::value(t(w::views::<N>(ws,u,arm))))) by {
        assert forall|u:w::Rows|w::value(#[trigger] bit::<N>(c,p,u,arm))==w::value(t(w::views::<N>(ws,u,arm))) by {same::<N>(c,p,u,arm);}
    }
}
pub proof fn comparison<N:noise::Primitives>(c:Context,p:Program)
    requires fixed(c,p),w::good::<N>(honest(c,p)),
    ensures traffic::dist(two::scale()*count::<N>(c,p,false),two::scale()*count::<N>(c,p,true))
        <=w::cost::<N>(honest(c,p),tester(c,p)),
{
    endpoint::<N>(c,p,false);endpoint::<N>(c,p,true);
    w::comparison::<N>(honest(c,p),tester(c,p));
}
pub proof fn corrupt_only<N:noise::Primitives>(c:Context)
    ensures count::<N>(c,seq![],false)==count::<N>(c,seq![],true),
        w::cost::<N>(honest(c,seq![]),tester(c,seq![]))==0,
{}
pub proof fn tickets<N:noise::Primitives>(outer:Population,ctx:spec_fn(nat)->Context,p:Program)
    requires forall|j:nat| j<r::size(outer) ==> fixed(#[trigger] ctx(j),p) && w::good::<N>(honest(ctx(j),p)),
    ensures ({
        let val=|arm:bool|r::sum(outer,|j:nat| count::<N>(ctx(j),p,arm));
        traffic::dist(two::scale()*val(false),two::scale()*val(true))
            <=r::sum(outer,|j:nat|w::cost::<N>(honest(ctx(j),p),tester(ctx(j),p)))
    }),
{
    let a=|j:nat|count::<N>(ctx(j),p,false);let b=|j:nat|count::<N>(ctx(j),p,true);
    let f=|j:nat|w::cost::<N>(honest(ctx(j),p),tester(ctx(j),p));
    assert forall|j:nat|j<r::size(outer) implies traffic::dist(two::scale()*a(j),two::scale()*b(j))<=#[trigger] f(j) by {
        comparison::<N>(ctx(j),p);
    }
    r::collect(outer,a,b,f,two::scale());
}
}
