//! Retained padded responder and approved client. Only the two reached public prefixes leave this path.
use vstd::prelude::*;
use confined_boundary::{effects,noise_nk::{Primitives,Handshake,Channel},policy};
use crate::{client,nitro_client::{Attested,Authority,Initiator},provider,server};
use roster::{read,stopped,routing as r};
#[cfg(verus_keep_ghost)] use confined_boundary::{composition::Transport,handshake::Session};
verus! {
pub struct Flight {owner:usize,phase:u8,prefix:Vec<u8>}
impl Flight {
    pub closed spec fn socket(&self)->nat {self.owner as nat}
    pub closed spec fn phase(&self)->nat {self.phase as nat}
    pub closed spec fn bytes(&self)->Seq<u8>{self.prefix@}
    pub fn fragment(&self,owner:usize,phase:u8,offset:usize,budget:usize)->(v:Option<(&[u8],bool)>)
        ensures v.is_some()==(owner==self.socket() && phase==self.phase() && offset<=self.bytes().len()),
            v matches Some((b,end)) ==> {
                let rest=self.bytes().skip(offset as int);
                &&& end==(rest.len()<budget) && b@==(if end {rest}else{rest.take(budget as int)})
            },
    {
        if self.owner!=owner || self.phase!=phase || offset>self.prefix.len(){return None;}
        let rest=&self.prefix.as_slice()[offset..];
        if rest.len()<budget{Some((rest,true))}else{Some((&rest[..budget],false))}
    }
}
pub struct First<P:Primitives>{
    ready:client::Accepted<Handshake<P>>, service:server::Started<Handshake<P>>,packet:[u8;48],flight:Flight,
}
impl<P:Primitives> First<P> {
    pub closed spec fn packet(&self)->Seq<u8>{self.packet@}
    pub closed spec fn approved(&self)->client::Accepted<Handshake<P>>{self.ready}
    pub closed spec fn held(&self)->server::Started<Handshake<P>>{self.service}
    pub closed spec fn flight(&self)->Flight{self.flight}
    pub fn public(&self)->(f:&Flight) ensures *f==self.flight(), {&self.flight}
    pub open spec fn authorized(&self)->bool {self.approved().valid() && self.held().valid()
        && self.approved().session()==self.held().session() && self.packet()==self.approved().first()}
}
pub fn approve<P:Primitives,S:server::Primitives<Handshake=Handshake<P>>,A:Authority,N:Initiator<Handshake=Handshake<P>>,R:read::Stop>(
    h:provider::Held<Handshake<P>>,peer:&mut Attested<A,N>,expected:policy::Policy,k:&[u8;32],
    q:u32,r:u32,owner:usize,rule:&R)->(out:Option<First<P>>)
    requires server::bound::<S>(h.kept(),k,expected.deployment,q,r),h.kept().encoded(h.body()),
        forall|b:Seq<u8>| #[trigger] N::digest(b)==S::digest(b),
    ensures out matches Some(f) ==> f.authorized() && f.held()==h.kept() && f.flight().socket()==owner &&
        f.flight().phase()==1 && f.flight().bytes()==stopped::cut(effects::frame(f.packet()),rule.rule()) &&
        client::accepted::<Attested<A,N>>(expected,h.body(),k,f.approved(),f.packet()),
{
    let mut first=[0u8;48];
    let accepted=client::approve(peer,expected,k,h.advertised(),&mut first)?;
    proof {
        client::accepted_first::<Attested<A,N>>(expected,h.body(),k,accepted,first@);
        client::accepted_binding::<Attested<A,N>>(expected,h.body(),k,accepted,first@);
        server::offered_binding::<S>(h.kept(),k,expected.deployment,q,r,h.body());
        server::bound_valid::<S>(h.kept(),k,expected.deployment,q,r);
        assert(accepted.session().key==h.kept().session().key);
        assert(accepted.session()==h.kept().session());
        assert(effects::frame(first@).len()==52);
    }
    let prefix=read::read(rule,&first,52).bytes;
    Some(First{ready:accepted,service:h.resume(),packet:first,flight:Flight{owner,phase:1,prefix}})
}
// Provisioned roles; the host supplies the policy, public nonce and route.
pub fn begin<P:Primitives,S:server::Primitives<Handshake=Handshake<P>>,A:Authority,N:Initiator<Handshake=Handshake<P>>,R:read::Stop>(
    service:&mut S,peer:&mut Attested<A,N>,expected:policy::Policy,k:&[u8;32],q:u32,r:u32,owner:usize,rule:&R)
    ->(out:Option<First<P>>)
    requires forall|b:Seq<u8>| #[trigger] N::digest(b)==S::digest(b),
    ensures out matches Some(f) ==> {
        &&& f.authorized() && f.flight().socket()==owner && f.flight().phase()==1
        &&& f.flight().bytes()==stopped::cut(effects::frame(f.packet()),rule.rule())
        &&& exists|b:Seq<u8>| #[trigger] f.held().encoded(b) && server::bound::<S>(f.held(),k,expected.deployment,q,r)
            && client::accepted::<Attested<A,N>>(expected,b,k,f.approved(),f.packet())
    },
{
    let h=provider::fresh(service,k,expected.deployment,q,r)?;
    let f=approve::<P,S,A,N,R>(h,peer,expected,k,q,r,owner,rule)?;
    proof {assert(f.held().encoded(h.body()));}
    Some(f)
}
pub struct Second<P:Primitives>{ready:client::Accepted<Handshake<P>>,service:Channel<P>,packet:[u8;48],flight:Flight}
impl<P:Primitives> Second<P>{
    pub closed spec fn packet(&self)->Seq<u8>{self.packet@}
    pub closed spec fn approved(&self)->client::Accepted<Handshake<P>>{self.ready}
    pub closed spec fn kept(&self)->Channel<P>{self.service}
    pub closed spec fn flight(&self)->Flight{self.flight}
    pub fn public(&self)->(f:&Flight) ensures *f==self.flight(), {&self.flight}
}
pub fn respond<P:Primitives,R:read::Stop>(f:First<P>,rule:&R)->(out:Option<Second<P>>)
    requires f.authorized(),
    ensures out matches Some(s) ==> {
        &&& f.flight().bytes().len()==52 && s.approved()==f.approved()
        &&& s.kept().session()==f.held().session() && s.kept().transcript()==seq![f.packet(),s.packet()]
        &&& s.kept().sent().len()==0 && s.kept().received().len()==0
        &&& s.flight().socket()==f.flight().socket() && s.flight().phase()==2
        &&& s.flight().bytes()==stopped::cut(effects::frame(s.packet()),rule.rule())
    },
{
    if f.flight.prefix.len()!=52{return None;}
    let mut second=[0;48];
    let (service,_,_)=f.service.finish(&f.packet,&mut second)?;
    proof {assert(effects::frame(second@).len()==52);}
    let prefix=read::read(rule,&second,52).bytes;
    Some(Second{ready:f.ready,service,packet:second,flight:Flight{owner:f.flight.owner,phase:2,prefix}})
}
pub struct Complete<P:Primitives>{client:client::Established<Channel<P>>,service:Channel<P>}
impl<P:Primitives> Complete<P> {
    pub closed spec fn left(&self)->client::Established<Channel<P>>{self.client}
    pub closed spec fn right(&self)->Channel<P>{self.service}
}
pub fn finish<P:Primitives>(s:Second<P>)->(out:Option<Complete<P>>)
    requires s.approved().valid(),s.kept().session()==s.approved().session(),
        s.kept().transcript()==seq![s.approved().first(),s.packet()],
    ensures out matches Some(c) ==> s.flight().bytes().len()==52 && c.right()==s.kept() && c.left().valid() &&
        c.left().approval()==s.approved().approval() && c.left().transport().session()==c.right().session()
        && c.left().transport().transcript()==c.right().transcript(),
{
    if s.flight.prefix.len()!=52{return None;}
    let client=s.ready.finish(&s.packet)?;
    Some(Complete{client,service:s.service})
}
}
