//! Recover the parked keys from both native endpoints and their completed handshake flights.
use vstd::prelude::*;
use confined_boundary::{effects,handshake::Endpoint,composition::Transport};
use roster::{first,noise,odh_traffic as o,product::rows as rows,reduction::{self as k,Bytes,Pair},
    second_mix as m,split_law,stopped as st,two};
use crate::{delayed,native};
use noise::Secret;
verus! {
pub struct Row {pub start:two::Start,pub policy:st::Policies,pub row:nat}
impl Row {
    pub open spec fn index(self)->nat {rows::context(self.start.law,self.row)}
    pub open spec fn key(self)->nat {rows::key(self.start.law,self.row)}
    pub open spec fn names(self)->first::Powers {self.start.law.setup(self.key()).public().names}
    pub open spec fn caller(self)->o::Caller {(self.start.callers)(self.index())}
    pub open spec fn es(self)->Bytes {
        let p=self.start.law;(p.group.encode)(p.group.shared(p.setup(self.key()).keys))
    }
    pub open spec fn ee(self)->Bytes {
        let g=self.start.law.group;(g.encode)((g.dh)(self.caller().ephemeral,self.names().0))
    }
    pub open spec fn responder_ephemeral(self)->Bytes {((self.start.law.group.public)(self.caller().ephemeral))@}
    pub open spec fn prior<P:noise::Primitives>(self)->Bytes {o::initial::<P>(self.caller(),self.names())}
    pub open spec fn first_pair(self)->Pair {first::honest(self.start.law,self.key())}
    pub open spec fn second_pair<P:noise::Primitives>(self)->Pair {m::derive(m::mac::<P>(),self.first_pair().0,self.ee())}
    pub open spec fn park<P:noise::Primitives>(self)->delayed::Parked {delayed::park::<P>(self.start,self.policy,self.row)}
}
pub open spec fn starts<P:noise::Primitives>(j:Row,i:noise::Initiator<P>,r:noise::Responder<P>)->bool {
    let n=j.names();let x=j.caller();
    &&& i.session()==r.session() && i.session().key==n.1 && i.session().binding@==(x.binding)(n.1)
    &&& noise::write_relation::<P>(noise::protocol_model(),j.prior::<P>(),i.ephemeral(),n.1@,i.first(),i.chaining(),i.transcript_hash())
    &&& r.chaining()==noise::protocol_model() && r.transcript_hash()==j.prior::<P>()
}
// The second public key is checked against the native responder's emitted prefix.
// A provider can map several private encodings to that same public key.
pub open spec fn provider<P:noise::Primitives>(j:Row,i:noise::Initiator<P>,r:noise::Responder<P>)->bool {
    let n=j.names();
    &&& j.start.law.h==m::mac::<P>() && P::public_model(i.ephemeral())==n.0@ && P::public_model(r.private())==n.1@
    &&& P::dh_model(i.ephemeral(),n.1@)==Some(j.es()) && P::dh_model(r.private(),n.0@)==Some(j.es())
    &&& P::dh_model(i.ephemeral(),j.responder_ephemeral())==Some(j.ee()) && j.ee().len()==32
    &&& forall|e:Bytes| #[trigger] P::public_model(e).len()==32
    &&& forall|e:Bytes| #[trigger] P::public_model(e)==j.responder_ephemeral() ==> P::dh_model(e,n.0@)==Some(j.ee())
}
pub open spec fn reads(j:Row,one:Bytes,two:Bytes)->bool {
    let n=j.names();let p=(j.policy)(j.index());let offer=st::offered(p,n.1);
    let h=st::first_read(p,offer,one);
    &&& st::accept(p,n.1,offer)
    &&& h.first==Some(effects::frame(one))
    &&& st::second_read(p,h,two).second==Some(effects::frame(two))
}
pub open spec fn flights<P:noise::Primitives>(j:Row,one:Bytes,two:Bytes)->bool {
    let x=j.caller();let n=j.names();let a=j.first_pair();let z=o::flight::<P>(j.start.law.group,x,n,a.1);
    &&& one==o::packet::<P>(x,n,a.1)
    &&& two==m::flight::<P>(z.public,z.prior,j.second_pair::<P>())
}
pub proof fn first_flight<P:noise::Primitives>(j:Row,i:noise::Initiator<P>,r:noise::Responder<P>)
    requires starts(j,i,r),provider(j,i,r),
    ensures ({
        let a=j.first_pair();let n=j.names();let x=j.caller();
        &&& i.chaining()==a.0 && i.first()==o::packet::<P>(x,n,a.1)
        &&& i.first().take(32)==n.0@
        &&& i.transcript_hash()==o::flight::<P>(j.start.law.group,x,n,a.1).prior
    }),
{
    first::protocol();first::noise::<P>(j.start.law,j.key());k::source::<P>(noise::protocol_model(),j.es());
    m::reached::<P>(noise::protocol_model(),j.prior::<P>(),i.ephemeral(),j.names().1@,i.first(),i.chaining(),i.transcript_hash(),j.es());
    assert(i.first().take(32) =~= j.names().0@);
}
pub proof fn emitted<P:noise::Primitives>(j:Row,i:noise::Initiator<P>,r:noise::Responder<P>,two:Bytes,
    c:noise::Channel<P>,ck:Bytes,h:Bytes,e:Bytes,input:Bytes)
    requires starts(j,i,r),provider(j,i,r),two.take(32)==j.responder_ephemeral(),m::produced::<P>(r,i.first(),two,c,ck,h,e,input),
    ensures flights::<P>(j,i.first(),two),m::server_keys(c,j.second_pair::<P>().0),
{
    first_flight::<P>(j,i,r);first::protocol();first::noise::<P>(j.start.law,j.key());
    assert(two.take(32) =~= P::public_model(e));
    assert(input==j.ee());assert(ck==i.chaining());assert(h==i.transcript_hash());
}
pub proof fn parked<P:noise::Primitives>(j:Row,one:Bytes,two:Bytes)
    requires flights::<P>(j,one,two),reads(j,one,two),
    ensures j.park::<P>().history.first==Some(effects::frame(one)),j.park::<P>().history.second==Some(effects::frame(two)),
        j.park::<P>().keys==Some(split_law::derive(m::mac::<P>(),j.second_pair::<P>().0)),
{}
pub struct Answer<P:noise::Primitives>{server:noise::Channel<P>,second:[u8;48]}
impl<P:noise::Primitives> Answer<P>{
    pub closed spec fn server(&self)->noise::Channel<P>{self.server}
    pub closed spec fn wire(&self)->Bytes{self.second@}
}
// The physical bytes supplied here come from the initiator's first output.
pub fn answer<P:noise::Primitives>(r:noise::Responder<P>,first:&[u8;48],Ghost(i):Ghost<noise::Initiator<P>>,Ghost(j):Ghost<Row>)
    ->(out:Option<Answer<P>>)
    requires first@==i.first(),starts(j,i,r),provider(j,i,r),
    ensures out matches Some(a) ==> {
        &&& a.server().endpoint()==Endpoint::Server && a.server().session()==i.session()
        &&& a.server().transcript()==seq![i.first(),a.wire()]
        &&& a.wire().take(32)==j.responder_ephemeral() ==> (flights::<P>(j,i.first(),a.wire()) && m::server_keys(a.server(),j.second_pair::<P>().0))
    },
{
    let mut second=[0u8;48];let server=native::responder(r,first,&mut second)?;
    proof {if second@.take(32)==j.responder_ephemeral() {
        let (ck,h,e,input)=choose|ck:Bytes,h:Bytes,e:Bytes,input:Bytes|m::produced::<P>(r,first@,second@,server,ck,h,e,input);
        emitted::<P>(j,i,r,second@,server,ck,h,e,input);
    }}
    Some(Answer{server,second})
}
pub struct PairOfChannels<P:noise::Primitives>{pub client:noise::Channel<P>,pub server:noise::Channel<P>,pub second:[u8;48]}
pub fn join<P:noise::Primitives>(i:noise::Initiator<P>,r:noise::Responder<P>,first:&[u8;48],Ghost(j):Ghost<Row>)
    ->(out:Option<PairOfChannels<P>>)
    requires starts(j,i,r),provider(j,i,r),i.first()==first@,
    ensures out matches Some(pair) ==> {
        let c=pair.client;let s=pair.server;let two=pair.second@;let p=j.park::<P>();
        &&& c.endpoint()==Endpoint::Client && s.endpoint()==Endpoint::Server && c.session()==s.session()
        &&& c.transcript()==seq![first@,two] && c.transcript()==s.transcript()
        &&& two.take(32)==j.responder_ephemeral() ==> {
            &&& flights::<P>(j,first@,two)
            &&& reads(j,first@,two) ==> {
                &&& p.keys==Some((c.send_key(),c.receive_key())) && p.keys==Some((s.receive_key(),s.send_key()))
                &&& p.history.first==Some(effects::frame(first@)) && p.history.second==Some(effects::frame(two))
            }
        }
    },
{
    let a=answer(r,first,Ghost(i),Ghost(j))?;
    let client=native::initiator(i,&a.second,Ghost(j.ee()))?;
    proof {if a.wire().take(32)==j.responder_ephemeral() {
        first_flight::<P>(j,i,r);if reads(j,first@,a.wire()){parked::<P>(j,first@,a.wire());}
    }}
    Some(PairOfChannels{client,server:a.server,second:a.second})
}
pub fn begin<P:noise::Primitives>(client:P,service:P,private:P::Secret,key:&[u8;32],binding:&[u8;32],first:&mut[u8;48],Ghost(j):Ghost<Row>)
    ->(out:Option<(noise::Initiator<P>,noise::Responder<P>)>)
    requires key@==P::public_model(private.view()),*key==j.names().1,binding@==(j.caller().binding)(*key),
    ensures out matches Some((i,r)) ==> starts(j,i,r) && i.first()==final(first)@ && r.private()==private.view(),
{
    let i=noise::initiate(client,key,binding,first)?;let r=noise::responder(service,private,binding);
    proof {assert(r.session().key==*key) by {assert(r.session().key@ =~= key@);assert(r.session().key =~= *key);}
        assert(i.session()==r.session());assert(starts(j,i,r));}
    Some((i,r))
}
}
