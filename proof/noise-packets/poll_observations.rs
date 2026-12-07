// This module receives only scheduling leakage. The native ppoll argument
// buffer, socket descriptor, errno, request bytes and model are absent.
use vstd::prelude::*;
use std::marker::PhantomData;
use super::NextPoll;
verus! {
type Brand<'a> = PhantomData<&'a mut &'a ()>;
#[derive(Clone,Copy)]
pub struct Route {pub row:usize,pub context:usize,pub worker:usize}
impl Route {
    pub fn same(&self,b:&Self)->(v:bool) ensures v==(*self==*b),
    {self.row==b.row && self.context==b.context && self.worker==b.worker}
}
#[derive(Clone,Copy)]
pub enum ResultClass {Zero,One,Error}
#[derive(Clone,Copy)]
pub struct VisibleReturn { pub result:ResultClass,pub cancellation:bool }
impl VisibleReturn {
    pub open spec fn consistent(&self)->bool {self.result is Error ==> self.cancellation}
    pub fn check(&self)->(b:bool) ensures b==self.consistent(),
    { !matches!(self.result,ResultClass::Error) || self.cancellation }
}
#[derive(Clone,Copy)]
pub enum Seen { Enter, Return(VisibleReturn), Stop }
#[derive(Clone,Copy)]
pub struct Observation {pub route:Route,pub ordinal:usize,pub event:Seen}
#[derive(Clone,Copy)]
pub enum State {Idle,Inside,Closed}
#[derive(Clone,Copy)]
pub struct Stamp {pub route:Route,pub ordinal:usize,pub result:VisibleReturn,pub enter:usize,pub finish:usize}
impl Stamp {
    pub open spec fn valid(&self)->bool {self.result.consistent() && self.enter<self.finish}
    pub closed spec fn began(&self)->nat {self.enter as nat}
    pub closed spec fn ended(&self)->nat {self.finish as nat}
}
pub struct Token<'a>{stamp:Stamp,brand:Brand<'a>}
impl Token<'_>{pub closed spec fn view(&self)->Stamp {self.stamp}}
pub struct Grant<'a>{route:Route,brand:Brand<'a>}
impl Grant<'_>{
    pub closed spec fn key(&self)->Route{self.route}
    pub fn public(&self)->(r:Route) ensures r==self.key(),{self.route}
}
#[derive(Clone,Copy)]
pub struct Row {key:Route,stage:State,ordinal:usize,enter:usize}
impl Row {
    pub closed spec fn key(&self)->Route{self.key}
    pub closed spec fn stage(&self)->State{self.stage}
    pub closed spec fn ordinal(&self)->nat{self.ordinal as nat}
    pub closed spec fn entered(&self)->nat{self.enter as nat}
    pub open spec fn fits(&self,i:int,n:nat)->bool {self.key().row==i && (self.stage() is Inside ==> self.entered()<n)}
}
pub struct Book<'a>{rows:Vec<Row>,clock:usize,brand:Brand<'a>}
impl<'a> Book<'a>{
    pub closed spec fn rows(&self)->Seq<Row>{self.rows@}
    pub closed spec fn clock(&self)->nat{self.clock as nat}
    pub closed spec fn valid(&self)->bool{
        forall|i:int| 0<=i<self.rows().len() ==> #[trigger] self.rows()[i].fits(i,self.clock())
    }
    pub(crate) fn register(&mut self,context:usize,worker:usize)->(g:Grant<'a>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).clock()==old(self).clock(),
            final(self).rows()==old(self).rows().push(final(self).rows().last()),
            g.key()==(Route{row:old(self).rows().len() as usize,context,worker}),g.key().row==old(self).rows().len(),
            final(self).rows().last().key()==g.key(),final(self).rows().last().stage() is Idle,
            final(self).rows().last().ordinal()==0,
    {
        let route=Route{row:self.rows.len(),context,worker};
        self.rows.push(Row{key:route,stage:State::Idle,ordinal:0,enter:0});
        assert forall|i:int| 0<=i<self.rows().len() implies #[trigger] self.rows()[i].fits(i,self.clock()) by {
            if i<old(self).rows().len(){assert(old(self).rows()[i].fits(i,old(self).clock()));}
        }
        assert(self.valid());Grant{route,brand:PhantomData}
    }
    pub open spec fn admitted(&self,e:Observation)->bool{
        let i=e.route.row as int;
        &&& self.clock()<usize::MAX && i<self.rows().len() && self.rows()[i].key()==e.route && self.rows()[i].ordinal()==e.ordinal
        &&& match e.event{
            Seen::Enter=>self.rows()[i].stage() is Idle,
            Seen::Return(v)=>self.rows()[i].stage() is Inside && v.consistent() && e.ordinal<usize::MAX,
            Seen::Stop=>!(self.rows()[i].stage() is Closed),
        }
    }
    // A rejected event still occupies a public trace index, and never creates a token.
    pub fn observe(&mut self,e:Observation)->(out:Option<Token<'a>>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).clock()==(if old(self).clock()<usize::MAX{old(self).clock()+1}else{old(self).clock()}),final(self).rows().len()==old(self).rows().len(),
            !old(self).admitted(e) ==> final(self).rows()==old(self).rows(),
            forall|i:int| 0<=i<old(self).rows().len() && i!=e.route.row ==> #[trigger] final(self).rows()[i]==old(self).rows()[i],
            out.is_some()==(old(self).admitted(e) && e.event is Return),
            old(self).admitted(e) ==> {
                let before=old(self).rows()[e.route.row as int];let after=final(self).rows()[e.route.row as int];
                &&& after.key()==before.key()
                &&& match e.event{
                    Seen::Enter=>after.stage() is Inside && after.entered()==old(self).clock() && after.ordinal()==before.ordinal(),
                    Seen::Return(v)=>after.ordinal()==before.ordinal()+1 && (if v.cancellation{after.stage() is Closed}else{after.stage() is Idle}),
                    Seen::Stop=>after.stage() is Closed && after.ordinal()==before.ordinal(),
                }
            },
            out matches Some(t) ==> t.view().valid() && t.view().route==e.route && t.view().ordinal==e.ordinal
                && e.event==Seen::Return(t.view().result) && t.view().ended()==old(self).clock()
                && t.view().began()==old(self).rows()[e.route.row as int].entered(),
    {
        let now=self.clock;if now==usize::MAX{return None;}self.clock+=1;
        assert forall|j:int| 0<=j<self.rows().len() implies #[trigger] self.rows()[j].fits(j,self.clock()) by {assert(old(self).rows()[j].fits(j,old(self).clock()));}
        assert(self.valid());
        let i=e.route.row;if i>=self.rows.len(){return None;}
        assert(old(self).rows()[i as int].fits(i as int,old(self).clock()));
        let mut r=self.rows[i];if !r.key.same(&e.route) || r.ordinal!=e.ordinal{return None;}
        let out=match e.event {
            Seen::Enter if matches!(r.stage,State::Idle)=>{r.stage=State::Inside;r.enter=now;None},
            Seen::Return(v) if matches!(r.stage,State::Inside) && v.check() && r.ordinal<usize::MAX=>{
                r.ordinal+=1;r.stage=if v.cancellation{State::Closed}else{State::Idle};
                Some(Token{stamp:Stamp{route:e.route,ordinal:e.ordinal,result:v,enter:r.enter,finish:now},brand:PhantomData})
            },
            Seen::Stop=>{r.stage=State::Closed;None},_=>None,
        };
        self.rows.set(i,r);
        assert forall|j:int| 0<=j<self.rows().len() implies #[trigger] self.rows()[j].fits(j,self.clock()) by {
            if i!=j {assert(old(self).rows()[j].fits(j,old(self).clock()));}
        }
        assert(self.valid());out
    }
}
pub struct Factory<'a>{brand:Brand<'a>}
impl<'a> Factory<'a>{pub fn book(self)->(b:Book<'a>) ensures b.valid(),b.rows().len()==0,b.clock()==0,
    {Book{rows:Vec::new(),clock:0,brand:PhantomData}}}

/// The public demultiplexer buffers only returns that have already occurred.
/// Dequeuing one row preserves the order and ownership of all foreign tokens.
pub struct Inbox<'a>{pending:Vec<Token<'a>>}
impl<'a> Inbox<'a>{
    pub closed spec fn pending(&self)->Seq<Token<'a>>{self.pending@}
    pub fn new()->(v:Self) ensures v.pending().len()==0,{Inbox{pending:Vec::new()}}
    pub fn len(&self)->(n:usize) ensures n==self.pending().len(),{self.pending.len()}
    pub fn deposit(&mut self,t:Token<'a>) ensures final(self).pending()==old(self).pending().push(t),{self.pending.push(t)}
    pub fn claim(&mut self,route:Route,ordinal:usize)->(v:Option<Token<'a>>)
        ensures v matches Some(t) ==> t.view().route==route && t.view().ordinal==ordinal
            && exists|j:int| 0<=j<old(self).pending().len() && old(self).pending()[j]==t
                && final(self).pending()==old(self).pending().remove(j)
                && (forall|i:int| 0<=i<j ==> #[trigger] old(self).pending()[i].view().route!=route),
            v.is_none() ==> final(self).pending()==old(self).pending()
                && (forall|j:int| 0<=j<old(self).pending().len() && #[trigger] old(self).pending()[j].view().route==route
                    && (forall|k:int| 0<=k<j ==> #[trigger] old(self).pending()[k].view().route!=route)
                    ==> old(self).pending()[j].view().ordinal!=ordinal),
    {
        let mut i=0usize;
        while i<self.pending.len()
            invariant i<=self.pending.len(),self.pending()==old(self).pending(),
                forall|j:int| 0<=j<i ==> #[trigger] self.pending()[j].view().route!=route,
            decreases self.pending.len()-i,
        {
            if self.pending[i].stamp.route.same(&route){
                if self.pending[i].stamp.ordinal!=ordinal {
                    assert forall|j:int| 0<=j<old(self).pending().len() && #[trigger] old(self).pending()[j].view().route==route
                        && (forall|k:int| 0<=k<j ==> #[trigger] old(self).pending()[k].view().route!=route)
                        implies old(self).pending()[j].view().ordinal!=ordinal by {
                        if j<i {assert(self.pending()[j].view().route!=route);}
                        else if i<j {assert(old(self).pending()[i as int].view().route!=route);}
                    }
                    return None;
                }
                let t=self.pending.remove(i);
                assert(old(self).pending()[i as int]==t && self.pending()==old(self).pending().remove(i as int));
                return Some(t);
            }
            i+=1;
        }
        None
    }
}
/// Only a typed token already minted by this lexical board can be presented.
/// The public source receives just the route and next expected poll ordinal.
pub trait Current<'a>{
    fn now(&mut self,route:Route,ordinal:usize)->(t:Option<Token<'a>>)
        ensures t matches Some(v) ==> v.view().valid();
}
pub open spec fn certified(key:Route,s:Seq<Stamp>,bits:Seq<Option<bool>>)->bool{
        &&& s.len()<=bits.len()
        &&& forall|i:int| s.len()<=i<bits.len() ==> #[trigger] bits[i].is_none()
        &&& forall|i:int| 0<=i<s.len() ==> {
            let x=#[trigger] s[i];
            &&& x.valid() && x.route==key && x.ordinal==i && bits[i]==Some(x.result.cancellation)
            &&& x.result.cancellation ==> i+1==s.len()
            &&& i>0 ==> s[i-1].ended()<x.began()
        }
    }

proof fn add_stamp(key:Route,s:Seq<Stamp>,bits:Seq<Option<bool>>,x:Stamp)
    requires certified(key,s,bits),s.len()==bits.len(),x.valid(),x.route==key,x.ordinal==s.len(),
        forall|i:int| 0<=i<s.len() ==> !#[trigger] s[i].result.cancellation,
        s.len()>0 ==> s.last().ended()<x.began(),
    ensures certified(key,s.push(x),bits.push(Some(x.result.cancellation))),
{
    let t=s.push(x);let b=bits.push(Some(x.result.cancellation));
    assert forall|i:int| 0<=i<t.len() implies {
        let y=#[trigger] t[i];
        &&& y.valid() && y.route==key && y.ordinal==i && b[i]==Some(y.result.cancellation)
        &&& y.result.cancellation ==> i+1==t.len()
        &&& i>0 ==> t[i-1].ended()<y.began()
    } by {if i<s.len(){assert(t[i]==s[i]);assert(!s[i].result.cancellation);}
        else {assert(i==s.len());if i>0{assert(t[i-1]==s.last());}}}
}
proof fn add_none(key:Route,s:Seq<Stamp>,bits:Seq<Option<bool>>)
    requires certified(key,s,bits),
    ensures certified(key,s,bits.push(None)),
{
    assert forall|i:int| s.len()<=i<bits.push(None).len() implies #[trigger] bits.push(None)[i].is_none() by {
        if i<bits.len(){assert(bits[i].is_none());}
    }
}
pub struct Projected<'a,S:Current<'a>>{
    grant:Grant<'a>, live:S, index:usize, ended:bool,last:Option<usize>, stamps:Ghost<Seq<Stamp>>, outputs:Ghost<Seq<Option<bool>>>,
}
impl<'a,S:Current<'a>> Projected<'a,S> {
    pub closed spec fn key(&self)->Route{self.grant.key()}
    pub closed spec fn observations(&self)->Seq<Stamp>{self.stamps@}
    pub open spec fn provenance(&self)->bool{certified(self.key(),self.observations(),self.events())}
    pub fn new(grant:Grant<'a>,live:S)->(s:Self) ensures s.ready(),s.key()==grant.key(),s.events().len()==0,s.plan().is_none(),s.lane()==Some((grant.key().row,grant.key().context,grant.key().worker)),
    {Projected{grant,live,index:0,ended:false,last:None,stamps:Ghost(Seq::empty()),outputs:Ghost(Seq::empty())}}
    pub proof fn certificate(&self) requires self.ready(),ensures self.provenance(),self.lane()==Some((self.key().row,self.key().context,self.key().worker)),{}
    // The predecessor's generator requires no call after a missing/cancelling
    // poll. For the total NextPoll trait, repeated calls just append None.
    fn next_authorized(&mut self)->(bit:Option<bool>)
        requires old(self).ready(),!old(self).ended,
        ensures final(self).ready(),final(self).key()==old(self).key(),
            final(self).events()==old(self).events().push(bit),final(self).provenance(),
            bit.is_some()==(final(self).observations().len()==old(self).observations().len()+1),
    {
        let token=self.live.now(self.grant.route,self.index);
        if let Some(t)=token {
            let ordered=match self.last {None=>true,Some(n)=>n<t.stamp.enter};
            if ordered && self.index<usize::MAX && t.stamp.route.same(&self.grant.route) && t.stamp.ordinal==self.index {
                let b=t.stamp.result.cancellation;
                proof {add_stamp(self.key(),self.stamps@,self.outputs@,t.stamp);}
                self.index+=1;self.ended=b;self.last=Some(t.stamp.finish);
                proof { self.stamps=Ghost(self.stamps@.push(t.stamp));self.outputs=Ghost(self.outputs@.push(Some(b))); }
                return Some(b);
            }
        }
        self.ended=true;proof{add_none(self.key(),self.stamps@,self.outputs@);self.outputs=Ghost(self.outputs@.push(None));}None
    }
}
impl<'a,S:Current<'a>> NextPoll for Projected<'a,S>{
    closed spec fn ready(&self)->bool {
        self.index==self.stamps@.len() && (!self.ended ==> self.stamps@.len()==self.outputs@.len()
            && forall|i:int| 0<=i<self.stamps@.len() ==> !#[trigger] self.stamps@[i].result.cancellation)
            && self.provenance() && (self.last matches Some(n) ==> self.stamps@.len()>0 && n==self.stamps@.last().ended())
            && (self.last.is_none()==(self.stamps@.len()==0))
    }
    closed spec fn lane(&self)->Option<(usize,usize,usize)>{Some((self.key().row,self.key().context,self.key().worker))}
    closed spec fn plan(&self)->Option<Seq<bool>>{None}
    closed spec fn events(&self)->Seq<Option<bool>>{self.outputs@}
    fn next(&mut self)->(b:Option<bool>){
        if self.ended {proof{add_none(self.key(),self.stamps@,self.outputs@);self.outputs=Ghost(self.outputs@.push(None));}return None;}
        self.next_authorized()
    }
}
}
#[cfg(not(verus_keep_ghost))]
pub fn with_observations<R>(run:impl for<'a> FnOnce(Factory<'a>)->R)->R {run(Factory{brand:PhantomData})}
