use alloc::vec::Vec;
use crate::effects::Hash;
use crate::metered_receipt_bank::{Address,Bank,Cost,Demand,Input,Reply};
use crate::stream::{Raw,Step};
#[cfg(verus_keep_ghost)]
use crate::metered_receipt_bank::{block_total,limits,next_demand,organized,padding_budget,sound,started,sum,Lane,State};
use vstd::prelude::*;

verus! {
struct Endpoint<S:Raw> {key:Address,io:S,base:Ghost<Seq<u8>>}
pub struct Receiver<S:Raw,D:Hash> {streams:Vec<Endpoint<S>>,bank:Bank<D>}
pub enum Notice {Idle,Read(Step)}
pub enum Action {Publish(bool,usize),Stop}

spec fn aligned<S:Raw>(port:Endpoint<S>,x:State)->bool {
    port.key==x.address && port.io.received()==(port.base@+x.header)+x.body
}
spec fn network<S:Raw>(ports:Seq<Endpoint<S>>)->nat decreases ports.len(){
    if ports.len()==0{0}else{let p=ports.last();network(ports.drop_last())+(p.io.received().len()-p.base@.len()) as nat}
}
proof fn one_frame(n:nat)
    requires 26<=n<=61466,
    ensures 30*crate::hash_work::blocks(n)<=n+4,
            crate::hash_work::blocks(26)==1,crate::hash_work::blocks(56)==2,
{
    crate::hash_work::bounds(n);
    let z=crate::hash_work::blocks(n);
    if n<56 {assert(z==1) by(nonlinear_arith) requires 26<=n<56,z==(n+72)/64;}
    else {assert(30*z<=n+4) by(nonlinear_arith) requires n>=56,64*z<=n+72;}
}
proof fn cursor_step<S:Raw>(pre:Seq<Endpoint<S>>,post:Seq<Endpoint<S>>,pos:int,used:nat)
    requires pre.len()==post.len(),0<=pos<pre.len(),
        forall|j:int|0<=j<pre.len() && j!=pos ==> #[trigger] post[j]==pre[j],
        pre[pos].base@==post[pos].base@,pre[pos].base@.len()<=pre[pos].io.received().len(),
        post[pos].io.received().len()==pre[pos].io.received().len()+used,
    ensures network(post)==network(pre)+used,
    decreases pre.len() {
    let a=pre.drop_last();let b=post.drop_last();let end=pre.len()-1;
    assert(pre.last()==pre[end]);assert(post.last()==post[end]);
    if pos==end {assert(a =~= b);}
    else {
        assert forall|j:int|0<=j<a.len() && j!=pos implies #[trigger] b[j]==a[j] by{assert(a[j]==pre[j]);assert(b[j]==post[j]);}
        assert(a[pos]==pre[pos]);assert(b[pos]==post[pos]);
        cursor_step(a,b,pos,used);
    }
}
proof fn ledger<S:Raw,D:Hash>(ports:Seq<Endpoint<S>>,rows:Seq<Lane>)
    requires ports.len()==rows.len(),organized::<D>(rows),
        forall|i:int|0<=i<rows.len() ==> #[trigger] aligned(ports[i],rows[i].state()),
    ensures network(ports)==sum(rows,Cost::HeaderBytes)+sum(rows,Cost::BodyBytes),
        4*sum(rows,Cost::Hashes)<=sum(rows,Cost::HeaderBytes),
        26*sum(rows,Cost::Hashes)<=sum(rows,Cost::HashInput),
        30*block_total(rows)<=network(ports),5*sum(rows,Cost::Output)<=6*network(ports),
    decreases ports.len() {
    if ports.len()>0 {
        let a=ports.drop_last();let b=rows.drop_last();
        assert forall|i:int|0<=i<b.len() implies #[trigger] b[i].valid::<D>() by{assert(b[i]==rows[i]);}
        assert forall|i:int,j:int|0<=i<j<b.len() implies (#[trigger] b[i].state()).address!=(#[trigger] b[j].state()).address by{
            assert(b[i]==rows[i]);assert(b[j]==rows[j]);
        }
        assert forall|i:int|0<=i<b.len() implies #[trigger] aligned(a[i],b[i].state()) by {assert(a[i]==ports[i]);assert(b[i]==rows[i]);}
        ledger::<S,D>(a,b);
        let i=rows.len()-1;assert(ports.last()==ports[i]);assert(rows.last()==rows[i]);
        assert(aligned(ports[i],rows[i].state()));assert(rows[i].valid::<D>());crate::metered_receipt_bank::sound_lane::<D>(rows[i]);
        let x=rows[i].state();
        if x.hashed {one_frame(x.body.len());}
        if x.sent>0 {assert(x.header.len()==4 && x.body.len()>=26 && x.sent<=36);}

    }
}

impl<S:Raw,D:Hash> Receiver<S,D> {
    pub closed spec fn rows(&self)->Seq<Lane>{self.bank.rows()}
    pub closed spec fn count(&self)->nat{self.streams@.len()}
    pub closed spec fn received(&self,i:int)->Seq<u8>{self.streams@[i].io.received()}
    pub closed spec fn base(&self,i:int)->Seq<u8>{self.streams@[i].base@}
    pub closed spec fn returned(&self)->nat{network(self.streams@)}
    pub open spec fn work(&self,c:Cost)->nat{sum(self.rows(),c)}
    pub closed spec fn valid(&self)->bool{
        self.bank.valid() && self.count()==self.rows().len() &&
        forall|i:int|0<=i<self.count() ==> #[trigger] aligned(self.streams@[i],self.rows()[i].state())
    }
    pub closed spec fn other_slots(&self,prior:&Self,i:usize)->bool{
        forall|j:int|0<=j<prior.count() && j!=i ==> self.streams@[j]==prior.streams@[j] && self.rows()[j]==prior.rows()[j]
    }
    pub proof fn other_at(&self,prior:&Self,i:usize,j:int)
        requires self.other_slots(prior,i),0<=j<prior.count(),j!=i,
        ensures self.received(j)==prior.received(j),self.rows()[j]==prior.rows()[j],
    {}
    pub proof fn reached(&self,i:int)
        requires self.valid(),0<=i<self.count(),
        ensures self.received(i)==(self.base(i)+self.rows()[i].state().header)+self.rows()[i].state().body,
    {assert(aligned(self.streams@[i],self.rows()[i].state()));}
    pub fn new()->(s:Self) ensures s.valid(),s.count()==0,s.rows().len()==0,s.returned()==0 {
        Self{streams:Vec::new(),bank:Bank::empty()}
    }
    // A successful registration returns a stable ordinal. An already enrolled
    // key rejects the supplied new handle and leaves the original handle intact.
    pub fn register(&mut self,k:Address,port:S)->(added:Option<usize>)
        requires old(self).valid(),
        ensures final(self).valid(),added.is_some()==!(exists|i:int|0<=i<old(self).rows().len() &&
            (#[trigger] old(self).rows()[i].state()).address==k),
            added.is_none()==> *final(self)==*old(self),
            added.is_some()==> added.unwrap()==old(self).count() && final(self).count()==old(self).count()+1 &&
                final(self).rows().drop_last()==old(self).rows() && final(self).rows().last().state()==started(k) &&
                final(self).base(added.unwrap() as int)==port.received(),
            final(self).returned()==old(self).returned(),
    {
        let i=self.streams.len();
        if !self.bank.register(k){return None;}
        let ghost baseline=port.received();
        self.streams.push(Endpoint{io:port,key:k,base:Ghost(baseline)});
        assert(self.streams@.drop_last() =~= old(self).streams@);
        assert(self.streams@[i as int]==self.streams@.last());
        assert forall|j:int|0<=j<self.count() implies #[trigger] aligned(self.streams@[j],self.rows()[j].state()) by {
            if j<i {assert(self.streams@[j]==old(self).streams@[j]);assert(self.rows()[j]==old(self).rows()[j]);}
            else{assert(self.rows()[j]==self.rows().last());assert((baseline+Seq::<u8>::empty())+Seq::<u8>::empty() =~= baseline);}
        }
        Some(i)
    }
    pub fn act(&mut self,i:usize,action:Action)->(reply:Reply)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).count()==old(self).count(),final(self).returned()==old(self).returned(),
            i>=old(self).count() ==> reply is Ignored && *final(self)==*old(self),
            i<old(self).count() ==> crate::metered_receipt_bank::step::<D>(old(self).rows()[i as int].state(),
                final(self).rows()[i as int].state(),match action{Action::Stop=>Input::Stop,Action::Publish(p,n)=>Input::Publish(p,n)},reply),
    {
        if i>=self.streams.len(){return Reply::Ignored;}
        let k=self.streams[i].key;
        let cmd=match action{Action::Stop=>Input::Stop,Action::Publish(p,n)=>Input::Publish(p,n)};
        assert(aligned(self.streams@[i as int],self.rows()[i as int].state()));
        let r=self.bank.act(k,cmd);
        assert forall|j:int|0<=j<self.count() implies #[trigger] aligned(self.streams@[j],self.rows()[j].state()) by {
            let old=old(self).rows()[j].state();
            assert(aligned(self.streams@[j],old));
            if old.address==k {
                match action{Action::Stop=>{},Action::Publish(_,_)=>{match r{Reply::Sent(_)=>{},_=>{}}}}
            }
        }
        r
    }
    pub open spec fn ready(&self,i:usize,buffer_len:nat)->bool {
        i<self.count() && buffer_len>0 && next_demand(self.rows()[i as int].state())!=Demand::Done
    }
    pub fn pump(&mut self,i:usize,scratch:&mut[u8])->(notice:Notice)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).count()==old(self).count(),final(scratch).len()==old(scratch).len(),
            (notice is Read)==old(self).ready(i,old(scratch).len() as nat),
            final(self).other_slots(old(self),i),
            final(self).returned()==old(self).returned()+match notice{Notice::Read(Step::Progress(n))=>n as nat,_=>0nat},
            i<old(self).count() ==> final(self).base(i as int)==old(self).base(i as int),
            if let Notice::Read(step)=notice {
                let x=old(self).rows()[i as int].state();let y=final(self).rows()[i as int].state();
                match step {
                    Step::Progress(0)|Step::Failed=>y==State{stopped:true,..x},
                    Step::Interrupted=>y==x,
                    Step::Progress(n)=>if next_demand(x) is Header {
                        y.header==x.header+final(scratch)@.take(n as int) && y.body==x.body
                    } else {y.header==x.header && y.body==x.body+final(scratch)@.take(n as int)},
                }
            } else {true},
            match notice {
                Notice::Idle=>*final(self)==*old(self) && final(scratch)@==old(scratch)@,
                Notice::Read(s)=>i<old(self).count() && match s {
                    Step::Progress(n)=>n<=final(scratch).len() && final(self).received(i as int)==old(self).received(i as int)+final(scratch)@.take(n as int),
                    _=>final(self).received(i as int)==old(self).received(i as int),
                },
            },
    {
        if i>=self.streams.len() || scratch.len()==0{return Notice::Idle;}
        let demand=self.bank.demand(i);
        let room=match demand{Demand::Done=>return Notice::Idle,Demand::Header(n)|Demand::Body(n)=>n};
        let cap=if scratch.len()<room{scratch.len()}else{room};
        let x=Ghost(self.rows()[i as int].state());
        assert(old(self).rows()[i as int].valid::<D>());proof {crate::metered_receipt_bank::sound_lane::<D>(old(self).rows()[i as int]);}
        assert(aligned(self.streams@[i as int],x@));
        let k=self.streams[i].key;
        let step=self.streams[i].io.read_once(&mut scratch[..cap]);
        proof {assert(scratch@.subrange(0,cap as int) =~= scratch@.take(cap as int));}
        match step {
            Step::Progress(0)|Step::Failed=>{self.bank.act(k,Input::Stop);}
            Step::Interrupted=>{}
            Step::Progress(n)=>{
                let part=&scratch[..n];
                assert(part@ =~= scratch@.take(n as int));
                assert(scratch@.take(cap as int).take(n as int) =~= part@);
                let cmd=match demand {Demand::Header(_)=>Input::Header(part),_=>Input::Body(part)};
                let reply=self.bank.act(k,cmd);
                proof {
                    assert(matches!(reply,Reply::Consumed(u) if u==n));
                    let y=self.rows()[i as int].state();
                    assert((old(self).received(i as int)+part@) =~= (self.base(i as int)+y.header)+y.body);
                }
            }
        }
        proof {
            assert forall|j:int|0<=j<self.count() implies #[trigger] aligned(self.streams@[j],self.rows()[j].state()) by {
                if j!=i {assert(self.streams@[j]==old(self).streams@[j]);assert(old(self).rows()[j].state().address!=k);
                    assert(self.rows()[j]==old(self).rows()[j]);}
                else if let Step::Progress(0)=step{assert(scratch@.take(0) =~= Seq::<u8>::empty());}
            }
            assert(self.count()==old(self).count());
            assert forall|j:int|0<=j<old(self).count() && j!=i implies self.streams@[j]==old(self).streams@[j] && self.rows()[j]==old(self).rows()[j] by{assert(self.streams@[j]==old(self).streams@[j]);assert(old(self).rows()[j].state().address!=k);}
            assert(self.other_slots(old(self),i));
            if let Step::Progress(0)=step {assert(scratch@.take(0) =~= Seq::<u8>::empty());assert(scratch@.take(cap as int).take(0) =~= Seq::<u8>::empty());}
        }
        proof {
            let used=match step{Step::Progress(n)=>n as nat,_=>0nat};
            assert forall|j:int|0<=j<old(self).streams@.len() && j!=i implies #[trigger] self.streams@[j]==old(self).streams@[j] by{}
            assert(self.received(i as int).len()==old(self).received(i as int).len()+used);
            cursor_step(old(self).streams@,self.streams@,i as int,used);
        }
        Notice::Read(step)
    }
    pub proof fn budget(&self)
        requires self.valid(),
        ensures ({
            let r=self.returned();let p=self.work(Cost::Hashes);let h=self.work(Cost::HeaderBytes);
            let b=self.work(Cost::BodyBytes);let x=self.work(Cost::HashInput);let z=block_total(self.rows());
            &&& r==h+b && x<=b && 4*p<=h && 26*p<=x && p<=r/30 && p<=self.count()
            &&& x+4*p<=r && x<=61466*self.count() && self.work(Cost::Output)<=36*self.count()
            &&& z<=961*p && z<=(r+68*p)/64 && z<=r/30 && self.work(Cost::Output)<=(6*r)/5
        }) {
        ledger::<S,D>(self.streams@,self.rows());
        let c=self.count();let r=self.returned();let p=self.work(Cost::Hashes);let x=self.work(Cost::HashInput);let b=self.work(Cost::BodyBytes);
        self.bank.stopped_prefix(c,b);padding_budget::<D>(&self.bank,c,b);
        let z=block_total(self.rows());let output=self.work(Cost::Output);
        assert(z<=r/30) by(nonlinear_arith) requires 30*z<=r;
        assert(output<=(6*r)/5) by(nonlinear_arith) requires 5*output<=6*r;
        assert(p<=r/30) by(nonlinear_arith) requires 30*p<=r;
        assert((x+72*p)/64<=(r+68*p)/64) by(nonlinear_arith) requires x+4*p<=r;
    }
}
}
