//! Finite schedules of raw receives on an outstanding original addressed ticket.
use vstd::prelude::*;
use confined_boundary::stream::{Raw,Step};
#[cfg(verus_keep_ghost)] use confined_boundary::effects;
use crate::{frame_backend, pending::Returned, returned_prefix, wire_port::Read};
verus! {
pub enum Action { Receive, Finish }
pub enum RawRow { Bytes(Vec<u8>), Eof, Interrupted, Failed }
// A positive row retains even a mismatching physical fragment.
pub enum Observation { Idle, Raw(Read,usize,usize,RawRow), Complete(Read,Returned) }

pub struct Lane<S:Raw> {
    stream:S, key:Read, body:Vec<u8>, prefix:Vec<u8>, faulted:bool, done:bool,
}
impl<S:Raw> Lane<S> {
    pub closed spec fn key(&self)->Read {self.key}
    pub closed spec fn frame(&self)->Seq<u8> {effects::frame(self.body@)}
    pub closed spec fn prefix(&self)->Seq<u8> {self.prefix@}
    pub closed spec fn done(&self)->bool {self.done}
    pub closed spec fn failed(&self)->bool {self.faulted}
    pub closed spec fn received(&self)->Seq<u8> {self.stream.received()}
    pub open spec fn cap(&self)->int {
        let remaining=self.frame().len()-self.key().offset;
        if remaining<self.key().budget {remaining}else{self.key().budget as int}
    }
    pub closed spec fn valid(&self)->bool {
        &&& self.body.len()<=u32::MAX && self.body.len()+4<=usize::MAX
        &&& self.frame().len()==self.body.len()+4
        &&& self.key.budget>0 && self.key.offset<=self.frame().len()
        &&& self.prefix.len()<=self.cap()
        &&& self.prefix@==self.frame().subrange(self.key.offset as int,self.key.offset+self.prefix.len())
        &&& self.done ==> self.prefix.len()==self.cap() && !self.faulted
    }
    // Caller binds the owned stream at its reached cursor to this address and frame.
    pub fn issue(stream:S,key:Read,body:Vec<u8>)->(r:Self)
        requires body.len()<=u32::MAX,body.len()+4<=usize::MAX,key.budget>0,key.offset<=body.len()+4,
        ensures r.valid(),r.key()==key,r.frame()==effects::frame(body@),r.prefix()==seq![],
            !r.done(),!r.failed(),r.received()==stream.received(),
    {
        let r=Self{stream,key,body,prefix:Vec::new(),faulted:false,done:false};
        assert(r.frame().subrange(key.offset as int,key.offset as int) =~= seq![]);
        r
    }
    fn advance(&mut self,a:Action)->(o:Observation)
        requires old(self).valid(),
        ensures effect(old(self),final(self),a,o),
    {
        if self.done || self.faulted {return Observation::Idle;}
        let key=self.key;
        let cut=key.offset+self.prefix.len();
        let target=core::cmp::min(self.body.len()+4-key.offset,key.budget);
        match a {
            Action::Finish=>{
                if self.prefix.len()!=target{return Observation::Idle;}
                self.done=true;
                let end=self.prefix.len()<key.budget;
                proof {
                    let rest=self.frame().skip(key.offset as int);
                    assert(self.prefix@ =~= if end {rest}else{rest.take(key.budget as int)});
                }
                let value=Returned::Data(self.prefix.clone(),end);
                assert(frame_backend::backed(key,self.frame(),value));
                let o=Observation::Complete(key,value);
                assert(effect(old(self),self,a,o));o
            },
            Action::Receive=>{
                if self.prefix.len()==target{return Observation::Idle;}
                let demand=target-self.prefix.len();
                let mut buf=vec![0u8;demand];
                let step=self.stream.read_once(&mut buf);
                let row=match step {
                    Step::Interrupted=>RawRow::Interrupted,
                    Step::Failed=>{self.faulted=true;RawRow::Failed},
                    Step::Progress(0)=>{self.faulted=true;RawRow::Eof},
                    Step::Progress(n)=>{
                        buf.truncate(n);
                        let matched=returned_prefix::check(&self.body,cut,demand,&buf).is_some();
                        if matched {
                            let ghost before=self.prefix@;
                            self.prefix.extend_from_slice(&buf);
                            assert(self.prefix@ =~= self.frame().subrange(key.offset as int,cut as int+n));
                        }else{self.faulted=true;}
                        RawRow::Bytes(buf)
                    },
                };
                proof {
                    assert(self.valid());
                    match &row {
                        RawRow::Bytes(b)=>{
                            let m=b@==self.frame().subrange(cut as int,cut as int+b.len());
                            assert(0<b.len()<=demand);
                            assert(self.received()==old(self).received()+b@);
                            assert(self.failed()==!m);
                            assert(self.prefix()==(if m{old(self).prefix()+b@}else{old(self).prefix()}));
                        },
                        RawRow::Eof | RawRow::Failed=>{
                            assert(self.failed() && self.received()==old(self).received() && self.prefix()==old(self).prefix());
                        },
                        RawRow::Interrupted=>{
                            assert(!self.failed() && self.received()==old(self).received() && self.prefix()==old(self).prefix());
                        },
                    }
                    assert(!self.done() && !old(self).failed() && !old(self).done());
                    assert(cut==key.offset+old(self).prefix().len());
                    assert(demand==old(self).cap()-old(self).prefix().len() && demand>0);
                    assert(self.key()==old(self).key() && self.frame()==old(self).frame());
                }
                let o=Observation::Raw(key,cut,demand,row);
                assert(effect(old(self),self,a,o));o
            },
        }
    }
}

pub open spec fn effect<S:Raw>(s:&Lane<S>,t:&Lane<S>,a:Action,o:Observation)->bool {
    &&& t.valid() && s.key()==t.key() && s.frame()==t.frame()
    &&& s.done() ==> t.done()
    &&& s.failed() ==> t.failed()
    &&& match o {
        Observation::Idle=>*s==*t && (s.done() || s.failed() ||
            (a is Receive && s.prefix().len()==s.cap()) || (a is Finish && s.prefix().len()<s.cap())),
        Observation::Complete(k,v)=>a is Finish && k==s.key() && !s.done() && !s.failed() && t.done()
            && s.prefix().len()==s.cap() && t.prefix()==s.prefix() && t.received()==s.received()
            && frame_backend::backed(k,s.frame(),v),
        Observation::Raw(k,cut,demand,row)=>a is Receive && k==s.key() && !s.done() && !s.failed() && !t.done()
            && cut==k.offset+s.prefix().len() && demand==s.cap()-s.prefix().len() && demand>0
            && match row {
                RawRow::Bytes(b)=>{let m=b@==s.frame().subrange(cut as int,cut as int+b.len());
                    0<b.len()<=demand && t.received()==s.received()+b@
                    && t.failed()==!m && t.prefix()==(if m{s.prefix()+b@}else{s.prefix()})},
                RawRow::Eof | RawRow::Failed=>t.failed() && t.received()==s.received() && t.prefix()==s.prefix(),
                RawRow::Interrupted=>!t.failed() && t.received()==s.received() && t.prefix()==s.prefix(),
            },
    }
}

pub open spec fn roster<S:Raw>(xs:Seq<Lane<S>>)->bool {
    forall|i:int| 0<=i<xs.len() ==> (#[trigger] xs[i]).valid() && xs[i].key().socket==i
}
pub open spec fn edge<S:Raw>(s:Seq<Lane<S>>,t:Seq<Lane<S>>,k:Read,a:Action,o:Observation)->bool {
    &&& roster(s) && roster(t) && s.len()==t.len()
    &&& if k.socket<s.len() && s[k.socket as int].key()==k {
        effect(&s[k.socket as int],&t[k.socket as int],a,o)
    }else{s==t && o is Idle}
    &&& forall|i:int| 0<=i<s.len() && i!=k.socket ==> #[trigger] t[i]==s[i]
}
pub fn dispatch<S:Raw>(lanes:&mut [Lane<S>],k:Read,a:Action)->(o:Observation)
    requires roster(old(lanes)@),
    ensures edge(old(lanes)@,final(lanes)@,k,a,o), roster(final(lanes)@), final(lanes)@.len()==old(lanes)@.len(),
        k.socket>=old(lanes)@.len() || old(lanes)@[k.socket as int].key()!=k ==> o is Idle && final(lanes)@==old(lanes)@,
        k.socket<old(lanes)@.len() && old(lanes)@[k.socket as int].key()==k ==>
            effect(&old(lanes)@[k.socket as int],&final(lanes)@[k.socket as int],a,o),
        forall|i:int| 0<=i<old(lanes)@.len() && i!=k.socket ==> #[trigger] final(lanes)@[i]==old(lanes)@[i],
{
    if k.socket>=lanes.len(){return Observation::Idle;}
    let tgt=lanes[k.socket].key;
    if tgt.socket!=k.socket || tgt.phase!=k.phase || tgt.offset!=k.offset || tgt.budget!=k.budget{return Observation::Idle;}
    lanes[k.socket].advance(a)
}

// Each report is paired with the snapshots immediately around its dispatch.
// The selected address, poll time, stopping point and interleaving are arbitrary.
pub proof fn short<S:Raw>(s:&Lane<S>,t:&Lane<S>,a:Action,k:Read,at:usize,demand:usize,b:Vec<u8>)
    requires s.valid(),effect(s,t,a,Observation::Raw(k,at,demand,RawRow::Bytes(b))),
        b.len()<demand,b@==s.frame().subrange(at as int,at as int+b.len()),
    ensures k==s.key(),t.key()==k,t.valid(),!t.done(),!t.failed(),
        t.prefix()==s.prefix()+b@, t.prefix().len()<t.cap(),t.received()==s.received()+b@,
        forall|next:&Lane<S>, report:Observation| #[trigger] effect(t,next,Action::Finish,report) ==> report is Idle,
{}
pub struct Call {pub key:Read,pub action:Action,pub observed:Observation}
pub open spec fn history<S:Raw>(states:Seq<Seq<Lane<S>>>,calls:Seq<Call>)->bool {
    states.len()==calls.len()+1 && roster(states[0]) && forall|j:int| 0<=j<calls.len() ==> {
        let c=#[trigger] calls[j];edge(states[j],states[j+1],c.key,c.action,c.observed)
    }
}
pub proof fn span<S:Raw>(states:Seq<Seq<Lane<S>>>,calls:Seq<Call>,i:int,j:int,lane:int)
    requires history(states,calls),0<=i<=j<=calls.len(),0<=lane<states[i].len(),
    ensures ({
        let s=states[i][lane];let t=states[j][lane];
        &&& states[i].len()==states[j].len() && t.valid()
        &&& s.key()==t.key() && s.frame()==t.frame()
        &&& s.prefix().len()<=t.prefix().len()
        &&& s.prefix()==t.prefix().take(s.prefix().len() as int)
        &&& s.done() ==> t.done()
    }),
    decreases j-i,
{
    if i==j {
        if i>0{let c=calls[i-1];assert(edge(states[i-1],states[i],c.key,c.action,c.observed));}
        assert(states[i][lane].prefix().take(states[i][lane].prefix().len() as int) =~= states[i][lane].prefix());
    }else{
        span(states,calls,i,j-1,lane);
        let c=calls[j-1];let m=states[j-1][lane];let t=states[j][lane];let s=states[i][lane];
        assert(edge(states[j-1],states[j],c.key,c.action,c.observed));
        if c.key.socket==lane && c.key==m.key() {
            assert(effect(&m,&t,c.action,c.observed));
            match c.observed {
                Observation::Raw(_,_,_,RawRow::Bytes(b)) if !t.failed()=>{
                    assert(t.prefix()==m.prefix()+b@);
                    assert(t.prefix().take(s.prefix().len() as int) =~= m.prefix().take(s.prefix().len() as int));
                }, _=>{},
            }
        }
    }
}
pub proof fn once<S:Raw>(states:Seq<Seq<Lane<S>>>,calls:Seq<Call>,i:int,j:int,k:Read)
    requires history(states,calls),0<=i<j<calls.len(), calls[i].observed matches Observation::Complete(first,_) && first==k,
    ensures !(calls[j].observed matches Observation::Complete(second,_) && second==k),
{
    let first=calls[i];let later=calls[j];
    assert(edge(states[i],states[i+1],first.key,first.action,first.observed));
    span(states,calls,i+1,j,k.socket as int);
    assert(edge(states[j],states[j+1],later.key,later.action,later.observed));
}
}
