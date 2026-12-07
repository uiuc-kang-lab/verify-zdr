//! An honest first flight through the checked client prefix and the issuing run.
pub mod client_prefix;
pub mod approval_book;
use approval_book::{Origin,Pick,Stamp};
#[cfg(verus_keep_ghost)]
use approval_book::{exact,offers};
use confined_boundary::{client,handshake::{self,Crypto},offer,policy};
use issued_outputs::{RawPort,Reply};
use query_driver::{Action,Address,Call,Command,Input};
use run_custody::{ApplicationRoute,Exchange,Run,Writing};
use std::marker::PhantomData;
use vstd::prelude::*;
use wire_origin::{Answer,Log,Owner,Payload};

verus! {
pub struct Decision<'p> {
    pub policy:policy::Policy<'p>,pub body:Seq<u8>,pub nonce:[u8;32],pub accepted:client::Approval,
    pub cut:Log,pub index:usize,
}
impl<'p> Decision<'p> {
    pub open spec fn source(&self)->Origin {offers(self.cut)[self.index as int]}
    pub open spec fn valid<C:client::Primitives>(&self)->bool {
        &&& client::approval_matches::<C>(self.policy,self.body,&self.nonce,self.accepted)
        &&& exact(offers(self.cut),self.nonce,self.body,Pick::One(self.index))
    }
}
// The document received by the client and the document in the issued offer
// may differ. Both must designate the same key, deployment, limits and nonce.
pub open spec fn issued_for(d:Decision,row:Exchange)->bool {
    let s=d.source();
    &&& row.0.port==Input::Context && row.0.address==Address::Context((s.context+1) as u128)
    &&& row.0.value matches issued_inputs::Value::Issue(_,ch) && ch==d.nonce@
    &&& row.1 matches Some(Reply::Context(_,issued_outputs::Issued::Ready(echo,w))) && {
        let body=w@.skip(4);
        &&& issued_outputs::wraps(echo@,d.nonce@) && issued_outputs::wraps(w@,body) && offer::valid(body)
        &&& body.take(172)==d.body.take(172) && d.accepted.key@==body.subrange(4,36)
        &&& d.accepted.max_request==offer::word(body,164) && d.accepted.max_response==offer::word(body,168)
    }
}
pub proof fn common_binding<C:client::Primitives,S:confined_boundary::server::Primitives>(d:Decision,row:Exchange,e:external_continuation::IssuedEpoch)
    requires d.valid::<C>(),issued_for(d,row),e.valid::<S>(),e.exchange()==row,
        forall|x:Seq<u8>| #[trigger] C::digest(x)==S::digest(x),
    ensures e.session().key==d.accepted.key,e.session().binding==d.accepted.binding,e.challenge()==d.nonce,e.context()==d.source().context,
{
    let b=e.offer();
    assert(b==row.1.unwrap()->Context_1->Ready_1@.skip(4));
    assert(b.take(172)==d.body.take(172));
    assert(e.challenge() =~= d.nonce);
    assert(e.session().key =~= d.accepted.key);
    let dep=d.accepted.deployment;
    assert forall|j:int| 0<=j<172 implies b[j]==d.body[j] by {assert(b.take(172)[j]==d.body.take(172)[j]);}
    assert(dep@[0]@+dep@[1]@+dep@[2]@+dep@[3]@ =~= d.body.subrange(36,164));
    assert(b.subrange(36,164) =~= d.body.subrange(36,164));
    assert(confined_boundary::preimage::deployment_input(&dep) =~= confined_boundary::preimage::DEPLOYMENT@+b.subrange(36,164));
    let h=C::digest(confined_boundary::preimage::deployment_input(&dep));
    assert(confined_boundary::preimage::binding_input(&d.nonce,&d.accepted.key,&h) =~=
        confined_boundary::preimage::BINDING@+confined_boundary::preimage::NOISE@+d.nonce@+d.accepted.key@+h@);
}
#[derive(Clone,Copy,PartialEq,Eq,Debug)]
pub enum Admission { Rejected,BuildFailed,Unmatched,Ambiguous,Unavailable,Enrolled(usize) }

pub struct Clients<'p,C:client::Primitives,G:RawPort,R:ApplicationRoute> {
    run:Run<G,R>, table:Vec<Stamp>, armed:Vec<Option<C::Handshake>>, decisions:Ghost<Seq<Decision<'p>>>,client:PhantomData<C>,
}
impl<'p,C:client::Primitives,G:RawPort,R:ApplicationRoute> Clients<'p,C,G,R> {
    pub closed spec fn run(&self)->Run<G,R>{self.run}
    pub open spec fn log(&self)->Log{self.run().relay().log()}
    pub open spec fn raw(&self)->Seq<Exchange>{self.run().raw()}
    pub closed spec fn approvals(&self)->Seq<Decision<'p>>{self.decisions@}
    pub closed spec fn table(&self)->Seq<Stamp>{self.table@}
    pub open spec fn linked(ds:Seq<Decision<'p>>,owners:Seq<usize>,log:Log)->bool {
        &&& ds.len()==owners.len()
        &&& forall|i:int| 0<=i<ds.len() ==> {
            let d=#[trigger] ds[i];
            &&& d.valid::<C>() && d.source().context==owners[i] && d.cut.is_prefix_of(log)
        }
    }
    pub closed spec fn pending(&self)->Seq<Option<C::Handshake>> {self.armed@}
    pub open spec fn primed(ds:Seq<Decision<'p>>,hs:Seq<Option<C::Handshake>>)->bool {
        &&& hs.len()==ds.len()
        &&& forall|i:int| 0<=i<hs.len() ==> ((#[trigger] hs[i]) matches Some(h) ==> {
            let a=ds[i].accepted;
            &&& h.session()==(handshake::Session{key:a.key,binding:a.binding}) && h.endpoint()==handshake::Endpoint::Client
            &&& h.stage()==0 && h.transcript().len()==0
        })
    }
    pub open spec fn valid(&self)->bool {
        Self::primed(self.approvals(),self.pending()) && self.run().valid() && approval_book::rows(self.table())==offers(self.log())
            && Self::linked(self.approvals(),self.run().relay().schedule().owners(),self.log())
    }
    pub proof fn public_storage(&self)
        requires self.valid(),ensures self.table().len()<=self.run().relay().limits().0,
    {approval_book::size(self.log());self.run.relay().resources();}

    pub proof fn origin(&self,id:usize)
        requires self.valid(),id<self.approvals().len(),
        ensures ({
            let d=self.approvals()[id as int];
            &&& d.valid::<C>() && d.source().at<d.cut.len() && d.cut.is_prefix_of(self.log())
            &&& issued_for(d,self.raw()[d.source().at as int])
        }),
    {
        let d=self.approvals()[id as int];
        approval_book::source(d.cut,d.index as int);
        let k=d.source().at as int;
        assert(d.cut[k]==self.log()[k]);
        issued_outputs::issued_public::history(&self.run.relay());
        let (ev,r)=self.raw()[k];
        let a=self.log()[k].2;
        assert(ev.port==Input::Context && ev.address==issued_inputs::replica(self.log()[k].0));
        assert(ev.value==issued_inputs::tuple(self.log()[k].1));
        assert(issued_outputs::view(a)==issued_outputs::interpret(ev,r).0);
        let b=a->Ready_0@;
        assert(r matches Some(Reply::Context(_,issued_outputs::Issued::Ready(_,w))) && w@.skip(4)==b);
        assert(b.take(172)==d.body.take(172));
        assert forall|j:int| 0<=j<172 implies b[j]==d.body[j] by {assert(b.take(172)[j]==d.body.take(172)[j]);}
        assert(b.subrange(4,36) =~= d.body.subrange(4,36));
    }
    proof fn extend(ds:Seq<Decision<'p>>,owners:Seq<usize>,old:Log,new:Log)
        requires Self::linked(ds,owners,old),old.is_prefix_of(new),
        ensures Self::linked(ds,owners,new),
    {
        assert forall|i:int| 0<=i<ds.len() implies ({
            let d=#[trigger] ds[i]; d.valid::<C>() && d.source().context==owners[i] && d.cut.is_prefix_of(new)
        }) by {
            let cut=ds[i].cut;
            assert forall|j:int| 0<=j<cut.len() implies cut[j]==new[j] by {assert(cut[j]==old[j]);}
        }
    }
    pub fn new(game:G,route:R,epochs:usize,attempts:usize)->(s:Self)
        requires game.sent().len()==0,route.configured(),
        ensures s.valid(),s.approvals().len()==0,s.table().len()==0,
    {
        let run=Run::new(game,route,epochs,attempts);
        proof {
            issued_outputs::issued_public::history(&run.relay());
            assert(run.relay().log().drop_last() =~= Seq::empty());
            approval_book::step(run.relay().log());
            assert(run.relay().log().last().0.channel==Input::Start);
            assert(offers(Seq::empty())==Seq::<Origin>::empty());
            assert(offers(run.relay().log())==Seq::<Origin>::empty());
        }
        let s=Self{run,table:Vec::new(),armed:Vec::new(),decisions:Ghost(Seq::empty()),client:PhantomData};
        assert(approval_book::rows(s.table()) =~= offers(s.log()));
        assert(Self::linked(s.approvals(),s.run().relay().schedule().owners(),s.log()));
        s
    }
    pub fn issue(&mut self,nonce:[u8;32])->(out:Option<(usize,Answer)>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).pending()==old(self).pending(),final(self).approvals()==old(self).approvals(),
            match out {
                None=>final(self).log()==old(self).log(),
                Some((ctx,a))=>final(self).log()==old(self).log().push((
                    Call{channel:Input::Context,context:ctx,session:0},Payload::Issue(wire_origin::cursor(old(self).log()),nonce),a)),
            },
    {
        let ghost past=self.log();
        let reply=self.run.issue(nonce);
        proof {
            if reply.is_some(){assert(self.log().drop_last() =~= past);approval_book::step(self.log());}
            assert(past.is_prefix_of(self.log()));
            Self::extend(self.approvals(),self.run.relay().schedule().owners(),past,self.log());
        }
        if let Some((id,Answer::Ready(b)))=&reply {
            proof {
                issued_outputs::issued_public::history(&self.run.relay());
                let i=self.log().len()-1;
                let (e,y)=self.raw()[i];
                assert(issued_outputs::interpret(e,y).0==issued_outputs::AnswerView::Ready(b@));
                assert(e.port==Input::Context);
                assert(offer::valid(b@));
            }
            let row=Stamp::new(*id,nonce,b,Ghost(past.len()));
            self.table.push(row);
            assert(approval_book::rows(self.table()) =~= offers(self.log()));
        }
        reply
    }

    pub fn approve(&mut self,c:&mut C,policy:policy::Policy<'p>,nonce:&[u8;32],body:&[u8])->(out:(Admission,Ghost<Option<client::Approval>>))
        requires old(self).valid(),
        ensures final(self).valid(),final(self).raw()==old(self).raw(),final(self).log()==old(self).log(),final(self).table()==old(self).table(),
            out.1@.is_none()==(out.0 is Rejected),
            out.1@ matches Some(a) ==> client::approval_matches::<C>(policy,body@,nonce,a),
            match out.0 {
                Admission::Rejected|Admission::BuildFailed=>true,
                Admission::Unmatched=>exact(offers(old(self).log()),*nonce,body@,Pick::Missing),
                Admission::Ambiguous=>exact(offers(old(self).log()),*nonce,body@,Pick::Ambiguous),
                Admission::Unavailable=>exists|i:usize| exact(offers(old(self).log()),*nonce,body@,Pick::One(i))
                    && (wire_origin::stopped(old(self).log()) || !(old(self).run().relay().schedule().eval(
                        Command::Attempt(offers(old(self).log())[i as int].context)).1 is Enrolled)),
                Admission::Enrolled(a)=>{
                    let d=final(self).approvals()[a as int];
                    &&& final(self).pending().drop_last()==old(self).pending() && final(self).pending()[a as int].is_some()
                    &&& a==old(self).approvals().len() && final(self).approvals()==old(self).approvals().push(d)
                    &&& d.cut==old(self).log() && d.policy==policy && d.nonce==nonce && d.body==body@ && Some(d.accepted)==out.1@
                },
            }, !(out.0 is Enrolled) ==> final(self).approvals()==old(self).approvals() && final(self).pending()==old(self).pending(),
    {
        let ghost pol=policy;
        let Some(approval)=client_prefix::check(c,policy,nonce,body) else {return (Admission::Rejected,Ghost(None))};
        let receipt=Ghost(Some(approval));
        let Some(h)=c.build_initiator(&approval.key,&approval.binding) else {return (Admission::BuildFailed,receipt)};
        let index=match approval_book::locate(&self.table,nonce,body){
            Pick::Missing=>return (Admission::Unmatched,receipt),
            Pick::Ambiguous=>return (Admission::Ambiguous,receipt),Pick::One(i)=>i,
        };
        let ctx=self.table[index].context();
        let ghost cut=self.log();
        let Some(id)=self.run.enroll(ctx) else{
            assert(exists|i:usize| exact(offers(cut),*nonce,body@,Pick::One(i)) &&
                (wire_origin::stopped(cut) || !(old(self).run().relay().schedule().eval(Command::Attempt(offers(cut)[i as int].context)).1 is Enrolled)));
            return (Admission::Unavailable,receipt)
        };
        self.armed.push(Some(h));
        proof {
            let d=Decision{policy:pol,body:body@,nonce:*nonce,accepted:approval,cut,index};
            assert(d.valid::<C>() && d.source().context==ctx);
            self.decisions=Ghost(self.approvals().push(d));
            assert(self.pending().drop_last() =~= old(self).pending());
            assert forall|i:int| 0<=i<self.pending().len() implies ((#[trigger] self.pending()[i]) matches Some(h) ==> {
                let a=self.approvals()[i].accepted; h.session()==(handshake::Session{key:a.key,binding:a.binding})
                    && h.endpoint()==handshake::Endpoint::Client && h.stage()==0 && h.transcript().len()==0
            }) by {if i<id {assert(old(self).pending()[i]==self.pending()[i]);assert(self.approvals()[i]==old(self).approvals()[i]);}}
            assert forall|i:int| 0<=i<self.approvals().len() implies ({
                let d=#[trigger] self.approvals()[i];
                d.valid::<C>() && d.source().context==self.run.relay().schedule().owners()[i] && d.cut.is_prefix_of(self.log())
            }) by {if i<id {assert(self.approvals()[i]==old(self).approvals()[i]);}}
        }
        (Admission::Enrolled(id),receipt)
    }

    proof fn traffic_step(&self,prev:&Self)
        requires prev.valid(),Self::primed(self.approvals(),self.pending()),self.run().valid(),self.approvals()==prev.approvals(),self.table()==prev.table(),
            self.run().relay().schedule().owners()==prev.run().relay().schedule().owners(),
            self.log()==prev.log() || (self.log()==prev.log().push(self.log().last()) && self.log().last().0.channel!=Input::Context),
        ensures self.valid(),
    {
        if self.log()!=prev.log(){
            assert(self.log().drop_last() =~= prev.log());
            approval_book::step(self.log());
        }
        assert(prev.log().is_prefix_of(self.log()));
        Self::extend(self.approvals(),self.run().relay().schedule().owners(),prev.log(),self.log());
    }
    pub fn forward(&mut self,id:usize,p:Payload,owner:Option<usize>)->(out:(Option<(Answer,Owner)>,Option<Writing<R>>))
        requires old(self).valid(),
        ensures final(self).valid(),final(self).approvals()==old(self).approvals(),
            final(self).pending()==old(self).pending(),
            out.0.is_some()==(!(p is First) && wire_origin::permitted(old(self).run().relay().schedule(),old(self).log(),id,p,owner)),
            match out.0 {None=>final(self).log()==old(self).log(),Some((a,_))=>{
                let at=final(self).log().last().0; at.channel==p.port() && at.channel!=Input::InitiatorFirst
                    && final(self).log()==old(self).log().push((at,p,a))
            }},
            out.1 matches Some(w) ==> w.valid() && w.provenance() && w.source()==final(self).raw(),
    {
        if matches!(p,Payload::First){return (None,None);}
        let out=self.run.traffic(id,p,owner);
        proof {self.traffic_step(old(self));}
        out
    }
    pub fn first(&mut self,id:usize)->(out:Option<Answer>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).approvals()==old(self).approvals(),
            out.is_some()==(id<old(self).pending().len() && old(self).pending()[id as int].is_some()
                && wire_origin::permitted(old(self).run().relay().schedule(),old(self).log(),id,Payload::First,None)),
            final(self).pending()==if out.is_some(){old(self).pending().update(id as int,None)}else{old(self).pending()},
            match out {None=>final(self).log()==old(self).log() && final(self).raw()==old(self).raw(),Some(a)=>{
                let d=old(self).approvals()[id as int];let ctx=d.source().context;
                let row=final(self).raw().last();
                &&& old(self).pending()[id as int] matches Some(h) && h.session()==(handshake::Session{key:d.accepted.key,binding:d.accepted.binding})
                    && h.endpoint()==handshake::Endpoint::Client && h.stage()==0 && h.transcript().len()==0
                &&& id<old(self).approvals().len() && d.valid::<C>() && d.cut.is_prefix_of(old(self).log())
                &&& d.source().at<d.cut.len() && issued_for(d,old(self).raw()[d.source().at as int])
                &&& final(self).log()==old(self).log().push((Call{channel:Input::InitiatorFirst,context:ctx,session:id},Payload::First,a))
                &&& final(self).raw()==old(self).raw().push(row)
                &&& row.0.address==Address::Session((ctx+1) as u128,(id+1) as u128) && row.0.value==issued_inputs::Value::Unit
                &&& a matches Answer::First(f) ==> row.1 matches Some(Reply::First(packet))
                    && packet.point@+packet.tag@==f@ && packet.frame@==application_frame::frame(f@)
            }},
    {
        if id>=self.armed.len() || self.armed[id].is_none(){return None;}
        let (reply,_)=self.run.traffic(id,Payload::First,None);
        if reply.is_some(){
            let _used=self.armed[id].take();
            assert(self.pending() =~= old(self).pending().update(id as int,None));
            assert forall|i:int| 0<=i<self.pending().len() implies ((#[trigger] self.pending()[i]) matches Some(h) ==> {
                let a=self.approvals()[i].accepted; h.session()==(handshake::Session{key:a.key,binding:a.binding})
                    && h.endpoint()==handshake::Endpoint::Client && h.stage()==0 && h.transcript().len()==0
            }) by {if i!=id {assert(self.pending()[i]==old(self).pending()[i]);}}
        }
        proof {
            self.traffic_step(old(self));
            query_driver::owners_step(old(self).run().relay().schedule(),Command::Ask(Input::InitiatorFirst,id));
            if let Some((a,_))=&reply {
                issued_outputs::issued_public::history(&self.run.relay());
                let i=self.log().len()-1; let at=self.log()[i].0;
                let (e,y)=self.raw()[i];
                assert(e.port==Input::InitiatorFirst && e.address==issued_inputs::replica(at));
                assert(id<old(self).approvals().len());
                old(self).origin(id);
                assert(e.value==issued_inputs::tuple(Payload::First));
                assert(issued_outputs::view(*a)==issued_outputs::interpret(e,y).0);
                if let Answer::First(f)=a {
                    assert(y is Some && y.unwrap() is First);
                    let p=y.unwrap()->First_0;
                    assert(issued_outputs::flight(p)==f@);
                    assert(issued_outputs::wraps(p.frame@,f@));
                    issued_outputs::issued_public::canonical(p.frame@);
                    assert(p.frame@.skip(4) =~= f@);
                }
            }
        }
        match reply {Some((a,_))=>Some(a),None=>None}
    }
}
}
