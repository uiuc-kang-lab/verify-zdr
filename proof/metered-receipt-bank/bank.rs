use alloc::vec::Vec;
use core::marker::PhantomData;
use vstd::prelude::*;
use crate::effects::Hash;
use crate::online_receipt::{Capture,Header};
#[cfg(verus_keep_ghost)]
use crate::online_receipt::{wire,capture_facts};
#[cfg(verus_keep_ghost)]
use crate::offer;

verus! {
#[derive(Copy,Clone,PartialEq,Eq)]
pub struct Address {pub lifetime:u64,pub attempt:u64}
#[derive(Copy,Clone)]
pub enum Input<'a> {Header(&'a [u8]), Body(&'a [u8]), Publish(bool,usize), Stop}
pub enum Reply {Ignored, Consumed(usize), Sent(Vec<u8>), Stopped}

pub struct State {
    pub address:Address,pub header:Seq<u8>,pub expected:Option<nat>,
    pub body:Seq<u8>,pub sent:nat,pub hashed:bool,pub stopped:bool,
}
pub open spec fn started(k:Address)->State {
    State{address:k,header:Seq::empty(),expected:None,body:Seq::empty(),sent:0,hashed:false,stopped:false}
}
pub open spec fn sound(x:State)->bool {
    x.header.len()<=4 && x.body.len()<=61466 && x.sent<=36 && x.hashed==(x.sent>4)
    && (x.expected.is_some() ==> x.header.len()==4 && 26<=x.expected.unwrap()<=61466 && x.body.len()<=x.expected.unwrap())
    && (x.expected.is_none() ==> x.body.len()==0 && x.sent==0)
    && (x.sent>0 ==> x.expected==Some(x.body.len()))
}
pub open spec fn take(room:nat,n:nat)->nat {if n<room{n}else{room}}
pub open spec fn step<D:Hash>(old:State,new:State,cmd:Input,reply:Reply)->bool {
    if old.stopped {new==old && reply is Ignored}
    else {match cmd {
        Input::Header(input)=>if old.expected.is_some() {new==old && reply is Ignored} else {
            let n=take((4-old.header.len()) as nat,input.len() as nat);
            let h=old.header+input@.take(n as int);let v=offer::word(h,0);
            let done=h.len()==4;let ok=done && 26<=v<=61466;
            new==State{header:h,expected:if ok{Some(v as nat)}else{None},stopped:done && !ok,..old}
                && reply==Reply::Consumed(n as usize)
        },
        Input::Body(input)=>if old.expected.is_none() {new==old && reply is Ignored} else {
            let n=take((old.expected.unwrap()-old.body.len()) as nat,input.len() as nat);
            new==State{body:old.body+input@.take(n as int),..old} && reply==Reply::Consumed(n as usize)
        },
        Input::Publish(attempted,target)=>{
            if attempted && old.expected==Some(old.body.len()) && old.sent<=target<=36 {
                match reply {
                    Reply::Sent(bytes)=> new==State{sent:target as nat,hashed:target>4,..old}
                         && bytes@==wire::<D>(old.body).subrange(old.sent as int,target as int),
                    _=>false,
                }
            } else {new==old && reply is Ignored}
        },
        Input::Stop=>new==State{stopped:true,..old} && reply is Stopped,
    }}
}

pub struct Lane {address:Address,head:Header,filled:usize,frame:Option<Capture>,stopped:bool}
impl Lane {
    pub closed spec fn state(&self)->State {
        State{address:self.address,header:self.head.prefix(),stopped:self.stopped,
            expected:match self.frame{Some(c)=>Some(c.limit()),None=>None},body:match self.frame {Some(c)=>c.bytes(),None=>Seq::empty()},
            sent:match self.frame{Some(c)=>c.published(),None=>0},hashed:self.frame.is_some() && self.frame.unwrap().hashed()}
    }
    pub closed spec fn valid<D:Hash>(&self)->bool {
        self.head.valid() && self.head.prefix().len()==self.filled && sound(self.state())
          && (self.frame.is_some() ==> self.frame.unwrap().valid::<D>())
    }
    fn new<D:Hash>(k:Address)->(out:Lane)
        ensures out.valid::<D>(),out.state()==started(k) {
        let head=Header::empty();assert(head.prefix()=~=Seq::<u8>::empty());
        Lane{address:k,head,filled:0,frame:None,stopped:false}
    }
    fn run<D:Hash>(&mut self,cmd:Input)->(reply:Reply)
        requires old(self).valid::<D>(),
        ensures final(self).valid::<D>(),step::<D>(old(self).state(),final(self).state(),cmd,reply) {
        if self.stopped{return Reply::Ignored;}
        match cmd {
            Input::Header(input)=>{
                if self.frame.is_some(){return Reply::Ignored;}
                let used=self.head.push(input);
                self.filled+=used;
                if self.filled==4 {
                    self.frame=self.head.open::<D>();
                    proof {if let Some(c)=&self.frame {capture_facts::<D>(c);assert(c.bytes()=~=Seq::<u8>::empty());}}
                    self.stopped=self.frame.is_none();
                }
                Reply::Consumed(used)
            },
            Input::Body(input)=>match self.frame.as_mut(){
                Some(c)=>{let used=c.fragment::<D>(input);proof{capture_facts::<D>(c);}Reply::Consumed(used)},
                None=>Reply::Ignored,
            },
            Input::Publish(attempted,target)=>match self.frame.as_mut(){
                Some(c)=>{let result=c.extend::<D>(attempted,target);proof{capture_facts::<D>(c);}
                    match result{Some(bytes)=>Reply::Sent(bytes),None=>Reply::Ignored}},
                None=>Reply::Ignored,
            },
            Input::Stop=>{self.stopped=true;Reply::Stopped},
        }
    }
}

#[derive(Copy,Clone)]
pub enum Cost {HeaderBytes,BodyBytes,Hashes,HashInput,Output}
pub open spec fn value(x:State,m:Cost)->nat {
    match m {Cost::HeaderBytes=>x.header.len(),Cost::BodyBytes=>x.body.len(),Cost::Hashes=>if x.hashed{1}else{0},
        Cost::HashInput=>if x.hashed{x.body.len()}else{0},Cost::Output=>x.sent}
}
pub open spec fn toll(x:State,cmd:Input,r:Reply,m:Cost)->nat {
    let first=match (cmd,r){(Input::Publish(_,t),Reply::Sent(_))=>x.sent<=4 && t>4,_=>false};
    match m {
        Cost::HeaderBytes=>match (cmd,r){(Input::Header(_),Reply::Consumed(n))=>n as nat,_=>0},
        Cost::BodyBytes=>match (cmd,r){(Input::Body(_),Reply::Consumed(n))=>n as nat,_=>0},
        Cost::Hashes=>if first{1}else{0},Cost::HashInput=>if first{x.body.len()}else{0},
        Cost::Output=>match r{Reply::Sent(bytes)=>bytes.len() as nat,_=>0},
    }
}
pub proof fn cost_step<D:Hash>(x:State,y:State,cmd:Input,r:Reply,m:Cost)
    requires sound(x),sound(y),step::<D>(x,y,cmd,r),
    ensures value(y,m)==value(x,m)+toll(x,cmd,r,m),y.address==x.address {
    if !x.stopped {
        match cmd {
            Input::Publish(_,target)=>if let Reply::Sent(b)=r {
                assert(wire::<D>(x.body).len()==36);
                assert(b.len()==target-x.sent);
            },
            Input::Body(input)=>if x.hashed {
                assert(x.expected==Some(x.body.len()));
                assert(x.body+input@.take(0)=~=x.body);
            },
            _=>{},
        }
    }
}
pub open spec fn sum(s:Seq<Lane>,m:Cost)->nat decreases s.len() {
    if s.len()==0{0}else{sum(s.drop_last(),m)+value(s.last().state(),m)}
}
proof fn bumped(s:Seq<Lane>,i:int,e:Lane,m:Cost)
    requires 0<=i<s.len(),
    ensures sum(s.update(i,e),m)+value(s[i].state(),m)==sum(s,m)+value(e.state(),m),decreases s.len() {
    let after=s.update(i,e);let tail=s.drop_last();
    if i+1==s.len() {assert(after.drop_last()=~=tail);assert(s.last()==s[i]);assert(after.last()==e);}
    else {
        assert(after.drop_last()=~=tail.update(i,e));assert(after.last()==s.last());assert(s[i]==tail[i]);
        bumped(tail,i,e,m);
    }
}
pub open spec fn organized<D:Hash>(s:Seq<Lane>)->bool {
    (forall|i:int| 0<=i<s.len() ==> #[trigger] s[i].valid::<D>())
    && (forall|i:int,j:int| 0<=i<j<s.len() ==> (#[trigger] s[i].state()).address!=(#[trigger] s[j].state()).address)
}
pub proof fn limits<D:Hash>(s:Seq<Lane>)
    requires organized::<D>(s),
    ensures sum(s,Cost::Hashes)<=s.len(),sum(s,Cost::HashInput)<=sum(s,Cost::BodyBytes),
        sum(s,Cost::Output)<=36*s.len(),sum(s,Cost::BodyBytes)<=61466*s.len(),
        sum(s,Cost::HeaderBytes)<=4*s.len(),decreases s.len() {
    if s.len()>0 {
        let tail=s.drop_last();
        assert forall|i:int| 0<=i<tail.len() implies #[trigger] tail[i].valid::<D>() by{assert(tail[i]==s[i]);}
        assert forall|i:int,j:int| 0<=i<j<tail.len() implies (#[trigger] tail[i].state()).address!=(#[trigger] tail[j].state()).address by{
            assert(tail[i]==s[i]);assert(tail[j]==s[j]);}
        limits::<D>(tail);assert(s.last()==s[s.len()-1]);assert(s[s.len()-1].valid::<D>());assert(sound(s.last().state()));
    }
}
pub struct Bank<D:Hash>{rows:Vec<Lane>,kind:PhantomData<D>}
impl<D:Hash> Bank<D>{
    pub closed spec fn rows(&self)->Seq<Lane>{self.rows@}
    pub open spec fn valid(&self)->bool{organized::<D>(self.rows())}
    pub open spec fn work(&self,m:Cost)->nat{sum(self.rows(),m)}
    pub fn empty()->(b:Self)
        ensures b.valid(),b.rows().len()==0,forall|m:Cost| #[trigger] b.work(m)==0 {
        Bank{rows:Vec::new(),kind:PhantomData}
    }
    fn locate(&self,k:Address)->(idx:Option<usize>)
        ensures match idx {Some(i)=>i<self.rows().len() && self.rows()[i as int].state().address==k,
            None=>forall|i:int|0<=i<self.rows().len() ==> (#[trigger] self.rows()[i].state()).address!=k} {
        let mut i=0;
        while i<self.rows.len()
            invariant i<=self.rows.len(),forall|j:int|0<=j<i ==> (#[trigger] self.rows()[j].state()).address!=k,
            decreases self.rows.len()-i,
        {
            let key=self.rows[i].address;
            if key.lifetime==k.lifetime && key.attempt==k.attempt{return Some(i);}
            i+=1;
        }
        None
    }
    pub fn register(&mut self,k:Address)->(added:bool)
        requires old(self).valid(),
        ensures final(self).valid(),added==!(exists|i:int|0<=i<old(self).rows().len() && (#[trigger] old(self).rows()[i].state()).address==k),
            !added ==> *final(self)==*old(self),
            added ==> final(self).rows().len()==old(self).rows().len()+1 && final(self).rows().drop_last()==old(self).rows()
                     && final(self).rows().last().state()==started(k),
            forall|m:Cost| #[trigger] final(self).work(m)==old(self).work(m) {
        if self.locate(k).is_some(){return false;}
        let lane=Lane::new::<D>(k);self.rows.push(lane);
        assert(self.rows().drop_last()=~=old(self).rows());
        assert forall|i:int| 0<=i<self.rows().len() implies #[trigger] self.rows()[i].valid::<D>()
            by{if i<old(self).rows().len(){assert(self.rows()[i]==old(self).rows()[i]);}};
        assert forall|i:int,j:int| 0<=i<j<self.rows().len() implies
            (#[trigger] self.rows()[i].state()).address!=(#[trigger] self.rows()[j].state()).address by{
                assert(self.rows()[i]==old(self).rows()[i]);if j<old(self).rows().len(){assert(self.rows()[j]==old(self).rows()[j]);}
            };
        true
    }
    pub fn act(&mut self,k:Address,cmd:Input)->(reply:Reply)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).rows().len()==old(self).rows().len(),
            (forall|i:int|0<=i<old(self).rows().len() ==> if (#[trigger] old(self).rows()[i].state()).address==k {
                step::<D>(old(self).rows()[i].state(),final(self).rows()[i].state(),cmd,reply) &&
                  (forall|m:Cost| #[trigger] final(self).work(m)==old(self).work(m)+toll(old(self).rows()[i].state(),cmd,reply,m))
            } else {old(self).rows()[i]==final(self).rows()[i]}),
            (!(exists|i:int|0<=i<old(self).rows().len() && (#[trigger] old(self).rows()[i].state()).address==k)) ==>
                *final(self)==*old(self) && reply is Ignored {
        let idx=match self.locate(k){Some(idx)=>idx,None=>return Reply::Ignored};
        let ghost original=self.rows();let ghost pos=idx as int;
        assert(original[pos].valid::<D>());assert(sound(original[pos].state()));
        let reply=self.rows[idx].run::<D>(cmd);
        let ghost current=self.rows()[pos];
        assert(current.valid::<D>());assert(sound(current.state()));
        assert(self.rows()=~=original.update(pos,current));
        assert forall|m:Cost| #[trigger] self.work(m)==old(self).work(m)+toll(original[pos].state(),cmd,reply,m) by {
            cost_step::<D>(original[pos].state(),current.state(),cmd,reply,m);
            bumped(original,pos,current,m);
        };
        proof {cost_step::<D>(original[pos].state(),current.state(),cmd,reply,Cost::Output);}
        assert forall|i:int|0<=i<self.rows().len() implies #[trigger] self.rows()[i].valid::<D>() by {if i!=pos{assert(self.rows()[i]==original[i]);}};
        assert forall|i:int,j:int| 0<=i<j<self.rows().len() implies
            (#[trigger] self.rows()[i].state()).address!=(#[trigger] self.rows()[j].state()).address by{
                assert(self.rows()[i].state().address==original[i].state().address);assert(self.rows()[j].state().address==original[j].state().address);
            };
        assert forall|i:int|0<=i<original.len() && (#[trigger] original[i].state()).address==k implies i==pos by{
            if i<pos || pos<i {assert(original[i].state().address!=original[pos].state().address);}
        };
        reply
    }
    pub proof fn stopped_prefix(&self,c:nat,b:nat)
        requires self.valid(),self.rows().len()<=c,self.work(Cost::BodyBytes)<=b,
        ensures self.work(Cost::Hashes)<=c,self.work(Cost::HashInput)<=b,
            self.work(Cost::HashInput)<=61466*c,self.work(Cost::Output)<=36*c,self.work(Cost::HeaderBytes)<=4*c {
        limits::<D>(self.rows());
    }
}
}
