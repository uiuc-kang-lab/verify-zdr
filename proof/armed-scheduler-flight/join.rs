//! Original offer issuer and original scheduler initiator enter the same selected traffic port.
use crate::{Admission,Clients};
use crate::custody_port::{self,Port,Switch};
use confined_boundary::{client,handshake::{self,Crypto},issued,noise_nk as nk,policy,preimage,server,
    source_transport_handoff::{Pair,Phase}};
#[cfg(verus_keep_ghost)] use confined_boundary::{composition::Transport,source_transport_handoff::primitive_laws};
use run_custody::ApplicationRoute;
use wire_origin::{Answer,Payload};
use vstd::prelude::*;

verus! {
pub struct Connected<'p,K:nk::Primitives,C:client::Primitives,R:ApplicationRoute> {
    pub clients:Clients<'p,C,Port,R>,control:Switch,pair:Option<Pair<K>>,initial:Ghost<Pair<K>>,offer:Ghost<Seq<u8>>,first:Ghost<Seq<u8>>,second:Ghost<Seq<u8>>,
}
impl<'p,K:nk::Primitives,C:client::Primitives,R:ApplicationRoute> Connected<'p,K,C,R> {
    pub closed spec fn initial(&self)->Pair<K>{self.initial@}
    pub closed spec fn scheduler(&self)->Clients<'p,C,Port,R>{self.clients}
    pub closed spec fn installed(&self)->bool{self.pair.is_some()}
    pub closed spec fn resident(&self)->Pair<K>{self.pair.unwrap()}
    pub closed spec fn offered(&self)->Seq<u8>{self.offer@}
    pub closed spec fn flights(&self)->Seq<Seq<u8>>{seq![self.first@,self.second@]}
    pub open spec fn bound(&self,policy:policy::Policy<'p>,nonce:[u8;32])->bool {
        let p=self.initial();let app=self.scheduler();let d=app.approvals()[0];let log=app.log();
        &&& self.installed() && self.resident().valid() && self.resident().stable_keys(&p)
        &&& app.valid() && d.source().context==0 && app.approvals().len()==1 && app.pending()[0].is_none()
        &&& client::approval_matches::<C>(policy,self.offered(),&nonce,d.accepted)
        &&& p.valid() && p.stage()==Phase::Request && p.client().transcript()==self.flights()
        &&& p.client().session()==(handshake::Session{key:d.accepted.key,binding:d.accepted.binding})
        &&& log.len()>=3
        &&& log[log.len()-3].2 matches Answer::First(f) && f@==self.flights()[0]
        &&& log[log.len()-2].1 matches Payload::Peer(f) && f@==self.flights()[0]
        &&& log[log.len()-2].2 matches Answer::Protected(s) && s@==self.flights()[1]
        &&& log.last().1 matches Payload::Finish(s) && s@==self.flights()[1]
        &&& log.last().2 is Finished
    }
}

pub fn connect<'p,K:nk::Primitives,C:client::Primitives<Handshake=nk::Handshake<K>>,
    S:server::Primitives<Handshake=nk::Handshake<K>>,R:ApplicationRoute>(
    checker:&mut C,issuer:&mut S,route:R,policy:policy::Policy<'p>,nonce:[u8;32],request:u32,response:u32,
)->(out:Option<Connected<'p,K,C,R>>)
    requires route.configured(),nk::dh_agreement::<K>(),primitive_laws::<K>(),
        forall|x:Seq<u8>| #[trigger] C::digest(x)==S::digest(x),
    ensures out matches Some(x) ==> x.bound(policy,nonce)
        && x.resident()==x.initial() && S::issued(x.offered().skip(176),x.initial().client().session().binding),
{
    let service=issued::Issued::<K>::issue(issuer,&nonce,policy.deployment,request,response)?;
    let ghost offer=service.body();let ghost session=service.session();
    let (mut control,port)=custody_port::new(nonce,service.bytes());
    let mut app=Clients::new(port,route,1,1);
    let Some((0,Answer::Ready(document)))=app.issue(nonce) else{return None;};
    if !policy::same_bytes(&document,service.bytes()) {return None;}
    let (admission,Ghost(a),_)=app.approve_session(checker,policy,&nonce,&document);
    if !matches!(admission,Admission::Enrolled(0)){return None;}
    if app.context_of(0)!=0 {return None;}
    assert(app.approvals()[0].source().context==0);
    proof {
        let approved=a.unwrap();
        assert(approved.key =~= session.key);
        assert forall|i:int| 0<=i<4 implies #[trigger] approved.deployment@[i]==policy.deployment@[i] by {}
        assert(approved.deployment@ =~= policy.deployment@);
        assert(approved.deployment =~= *policy.deployment);
        let dh=C::digest(preimage::deployment_input(policy.deployment));
        assert(dh==S::digest(preimage::deployment_input(policy.deployment)));
        assert(approved.binding==S::digest(preimage::binding_input(&nonce,&approved.key,&dh)));
        assert(approved.binding==session.binding);
    }
    let ticket=app.first_owned(0,&mut control)?;
    let ghost first_log=app.log();
    let (pending,first)=ticket.into_parts();
    let mut second=[0u8;48];let first_bytes=&first[..];assert(first_bytes@ =~= first@);
    let server=service.respond(first_bytes,&mut second)?;
    control.second(first,second);
    let Some((Answer::Protected(wire),_))=app.forward(0,Payload::Peer(first),None).0 else{return None;};
    if !policy::same_bytes(&wire,&second){return None;}
    let ghost second_log=app.log();
    let second_bytes=&wire[..];assert(second_bytes@ =~= wire@);
    assert(server.transcript() =~= pending.transcript().push(second_bytes@));
    let pair=issued::traffic(pending,server,second_bytes)?;
    let ghost started=pair;
    control.finish(wire);
    let Some((Answer::Finished,_))=app.forward(0,Payload::Finish(wire),None).0 else{return None;};
    proof {
        assert(started.client().transcript() =~= seq![first@,wire@]);
        assert(first_log.last().2 is First);
        assert(app.log()[app.log().len()-3]==first_log.last());
        assert(app.log()[app.log().len()-2]==second_log.last());
    }
    proof {
        let n=app.log().len() as int;
        assert(app.approvals().len()==1 && app.pending()[0].is_none());
        assert(app.approvals()[0].source().context==0);
        assert(client::approval_matches::<C>(policy,offer,&nonce,app.approvals()[0].accepted));
        assert(started.stable_keys(&started));
        assert(started.client().session()==session);
        assert(started.client().transcript()==seq![first@,wire@]);
        assert(app.log()[n-3].2 matches Answer::First(f) && f@==first@);
        assert(app.log()[n-2].1==Payload::Peer(first) && app.log()[n-2].2==Answer::Protected(wire));
        assert(app.log().last().1==Payload::Finish(wire) && app.log().last().2 is Finished);
    }
    Some(Connected{clients:app,control,pair:Some(pair),initial:Ghost(started),offer:Ghost(offer),first:Ghost(first@),second:Ghost(wire@)})
}
}

include!("data.rs.in");
