//! Poll-result disclosure for an independently scheduled selected handler.
//! The ordinary callback returns the same decision regardless of disclosure.
use super::*;
use crate::causal_sizing::PublicSizing;
pub use crate::registered_poll::{Book, Factory};
#[cfg(not(verus_keep_ghost))]
pub use crate::registered_poll::with_observations;
use crate::registered_poll::{Grant as PollGrant, Observation, ResultClass, Route, Seen, Stamp, VisibleReturn};

verus! {
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub enum Disclosure { Hidden, ResultClass, Cancellation }
pub type Past=(usize,Option<Stamp>);

pub open spec fn selected(rc:i32,revents:i16)->bool {
    rc<0 || (revents & 0x2038i16)!=0i16
}
pub open spec fn exposed(mode:Disclosure,r:VisibleReturn)->bool {
    r.cancellation && (mode==Disclosure::Cancellation || (mode==Disclosure::ResultClass && r.result is Error))
}
pub open spec fn outcome(rc:i32,revents:i16)->VisibleReturn {
    VisibleReturn{result:if rc<0{ResultClass::Error}else if rc==0{ResultClass::Zero}else{ResultClass::One},
        cancellation:selected(rc,revents)}
}
pub open spec fn vote(p:Past,s:usize)->Option<u32>{
    if s==p.0 && p.1.is_some(){Some(0u32)}else{None}
}
pub struct Watch<'b>{
    socket:usize,mode:Disclosure,grant:PollGrant<'b>,index:usize,public:Option<Stamp>,
    calls:Ghost<Seq<bool>>,origin:Ghost<(Order,Log)>,
}
impl<'b> Watch<'b>{
    pub closed spec fn key(&self)->Route{self.grant.key()}
    pub closed spec fn history(&self)->Past{(self.socket,self.public)}
    pub closed spec fn tape(&self)->Seq<bool>{self.calls@}
    pub closed spec fn registered(&self)->(Order,Log){self.origin@}
    pub closed spec fn disclosure(&self)->Disclosure{self.mode}
    pub closed spec fn next_index(&self)->usize{self.index}
    pub open spec fn valid(&self)->bool{
        let k=self.key();let o=self.registered().0;
        &&& o.valid() && o.socket()==self.history().0 && o.ep().context==k.context
        &&& o.cut().is_prefix_of(self.registered().1)
        &&& (self.next_index()==self.tape().len() || self.next_index()==usize::MAX)
        &&& (self.history().1 matches Some(x) ==> (x.valid() && x.route==k &&
            exposed(self.disclosure(),x.result) && x.ordinal<self.tape().len() && self.tape()[x.ordinal as int]))
    }
    pub fn enter(&self,book:&mut Book<'b>)
        requires self.valid(),old(book).valid(),
        ensures final(book).valid(),self.disclosure()==Disclosure::Hidden ==> *final(book)==*old(book),
    {
        if matches!(self.mode,Disclosure::Hidden) {return;}
        {
            book.observe(Observation{route:self.grant.public(),ordinal:self.index,event:Seen::Enter});
        }
    }
    /// The syscall returned to its private caller, but the allowed result
    /// has not reached the public observer. This endpoint does not own a book.
    pub fn undelivered(&mut self,rc:i32,revents:i16)->(cancel:bool)
        requires old(self).valid(),
        ensures final(self).valid(),cancel==selected(rc,revents),final(self).history()==old(self).history(),
            final(self).key()==old(self).key() && final(self).registered()==old(self).registered(),
            final(self).disclosure()==old(self).disclosure() && final(self).tape()==old(self).tape().push(cancel),
    {
        let cancel=rc<0 || (revents & 0x2038i16)!=0i16;
        if self.index<usize::MAX{self.index+=1;}
        proof {
            let before=self.calls@;
            self.calls=Ghost(before.push(cancel));
            if let Some(stamp)=self.public{
                assert(self.calls@[stamp.ordinal as int]==before[stamp.ordinal as int]);
            }
        }
        cancel
    }
    /// Called immediately after the same normal poll return as the selected callback.
    /// A successful result class by itself cannot release the cancellation decision.
    pub fn returned(&mut self,book:&mut Book<'b>,rc:i32,revents:i16)->(cancel:bool)
        requires old(self).valid(),old(book).valid(),
        ensures final(self).valid(),final(book).valid(),cancel==selected(rc,revents),
            final(self).key()==old(self).key() && final(self).registered()==old(self).registered(),
            final(self).disclosure()==old(self).disclosure() && final(self).history().0==old(self).history().0,
            final(self).tape()==old(self).tape().push(cancel),
            (old(self).history().1.is_some() || !exposed(old(self).disclosure(),outcome(rc,revents)))
                ==> final(self).history()==old(self).history(),
            final(self).history().1.is_some()==(old(self).history().1.is_some() ||
                (rc<=1 && exposed(old(self).disclosure(),outcome(rc,revents)) &&
                 old(book).admitted(Observation{route:old(self).key(),ordinal:old(self).next_index(),
                    event:Seen::Return(outcome(rc,revents))}))),
            old(self).disclosure()==Disclosure::Hidden ==> *final(book)==*old(book),
    {
        let i=self.index;
        let cancel=self.undelivered(rc,revents);
        let r=VisibleReturn{result:if rc<0{ResultClass::Error}else if rc==0{ResultClass::Zero}else{ResultClass::One},
            cancellation:cancel};
        assert(r==outcome(rc,revents));
        if matches!(self.mode,Disclosure::ResultClass) && 0<=rc && rc<=1 {
            // The registry sees the completed syscall, never a hidden bit.
            book.return_class(self.grant.public(),i);
        }else if !matches!(self.mode,Disclosure::Hidden) && rc<=1 {
            let t=book.observe(Observation{route:self.grant.public(),ordinal:i,event:Seen::Return(r)});
            if let Some(t)=t {
                if self.public.is_none() && cancel && (matches!(self.mode,Disclosure::Cancellation) || rc<0) {
                    let stamp=t.stamp();
                    assert(stamp.route==self.key() && stamp.ordinal==i && stamp.result==r && stamp.valid());
                    assert(exposed(self.mode,r));
                    assert(i<usize::MAX);
                    assert(self.tape()[i as int]==cancel);
                    self.public=Some(stamp);
                }
            }
        }
        cancel
    }
}
impl PublicSizing for Watch<'_> {
    type Past=Past;
    open spec fn past(&self)->Past {self.history()}
    open spec fn rule()->spec_fn(Past,usize)->Option<u32> {|p:Past,s:usize| vote(p,s)}
    fn choose(&self,socket:usize)->(out:Option<u32>) {
        if self.socket==socket && self.public.is_some(){Some(0)}else{None}
    }
}
/// Register one ready request on this board before invoking its protected handler.
/// Attribution of the OS worker to this registered connection belongs to deployment.
pub fn arm<'p,'b,C:client::Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint,P:PrivatePort<H>>(
    app:&Sessions<'p,C,G,R,H,P>,socket:usize,worker:usize,book:&mut Book<'b>,mode:Disclosure,
)->(out:Option<Watch<'b>>)
    requires app.valid(),old(book).valid(),
    ensures final(book).valid(),out matches Some(w) ==> ({
        let o=app.seats()[socket as int].account()->Active_0.order();
        &&& w.valid() && w.registered()==(o,app.log()) && w.history()==(socket,None)
        &&& w.key().context==o.ep().context && w.key().worker==worker && w.tape().len()==0
        &&& w.disclosure()==mode && app.response_due(socket)
    }),
{
    if socket>=app.seats.len(){return None;}
    let Account::Active(w)=&app.seats[socket].account else{return None;};
    if w.grant.is_none() || w.answered{return None;}
    let ctx=w.order.ep.context;
    if !book.unused(ctx,worker){return None;}
    let grant=book.register(ctx,worker);
    proof {assert(app.seats()[socket as int].valid::<C>(app.log()));}
    Some(Watch{socket,mode,grant,index:0,public:None,calls:Ghost(Seq::empty()),origin:Ghost((w.order,app.log()))})
}

/// One run must carry the same callback's ordinary returns into the selected
/// producer. Separately, the authorized stamped observation must actually have
/// reached the simulator by the handoff. A correctness comparison reads only
/// this provenance here, after the public choice.
pub open spec fn same_calls<'b,H:Checkpoint>(watch:&Watch<'b>,o:Order,p:&Produced<H>,prefix:Log)->bool{
    &&& watch.valid() && watch.registered().0==o && watch.registered().1.is_prefix_of(prefix)
    &&& watch.tape()==p.decisions()
}
pub proof fn witness<'a,'b,C:client::Primitives,F:FnMut()->bool>(
    watch:&Watch<'b>,o:Order,p:&Produced<selected_producer::Selected<'a,C,F>>,cut:Log,
)
    requires same_calls(watch,o,p,cut),p.valid(o.request(),o.ep().response),
        vote(watch.history(),o.socket())==Some(0u32),
    ensures p.completion()==confined_boundary::Completion::Cancelled && p.bytes().len()==10,
{
    let stamp=watch.history().1.unwrap();
    selected_producer::zero_after_poll(o,p,stamp.ordinal);
}
/// Qualification of the actual parked value for this socket and handoff cut.
pub proof fn at_handoff<'p,'a,'b,C:client::Primitives,G:RawPort,R:ApplicationRoute,X:client::Primitives,
        F:FnMut()->bool,P:PrivatePort<selected_producer::Selected<'a,X,F>>>(
    app:&Sessions<'p,C,G,R,selected_producer::Selected<'a,X,F>,P>,s:usize,watch:&Watch<'b>,
)
    requires app.valid(),app.pending(s).is_some(),vote(watch.history(),s)==Some(0u32),
        same_calls(watch,app.seats()[s as int].account()->Active_0.order(),&app.pending(s).unwrap(),app.log()),
    ensures app.pending(s).unwrap().completion()==confined_boundary::Completion::Cancelled &&
        app.pending(s).unwrap().bytes().len()==10,
{
    let w=app.seats()[s as int].account()->Active_0;
    assert(app.seats()[s as int].valid::<C>(app.log()));
    assert(w.valid::<C>() && w.order().socket()==s);
    witness(watch,w.order(),&app.pending(s).unwrap(),app.log());
}

}
