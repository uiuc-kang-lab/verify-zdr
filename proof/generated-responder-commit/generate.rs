pub mod generated_flight {
use super::*;
use crate::noise_nk::{self as nk, Primitives,Secret};
use crate::composition::Transport;
use crate::observer::Route;

verus! {
pub open spec fn initial_hash<P:Primitives>(secret:Seq<u8>,binding:Seq<u8>)->Seq<u8> {
    P::sha(P::sha(nk::protocol_model()+binding)+P::public_model(secret))
}
pub open spec fn positive<P:Primitives>(e:Seq<u8>,peer:Seq<u8>)->bool {
    exists|q:Seq<u8>|P::dh_model(e,peer)==Some(q) && exists|j:int|0<=j<32 && q[j]!=0
}
pub open spec fn make<P:Primitives>(s:Seq<u8>,e:Seq<u8>,binding:Seq<u8>,first:Seq<u8>)->Option<Seq<u8>>{
    let ck=nk::protocol_model();let h=initial_hash::<P>(s,binding);let peer=first.take(32);
    if !nk::accepts_packet::<P>(ck,h,s,first) || !positive::<P>(e,peer){None} else {
    let ck1=nk::hkdf_first::<P>(ck,P::dh_model(s,peer).unwrap());
    let h1=P::sha(P::sha(h+peer)+first.subrange(32,48));
    let public=P::public_model(e);let shared=P::dh_model(e,peer).unwrap();
    Some(public+P::seal_model(nk::hkdf_second::<P>(ck1,shared),0,P::sha(h1+public),Seq::empty()))}
}
pub open spec fn framed(body:Seq<u8>)->Seq<u8>{crate::offer::word_bytes(48)+body}
pub struct Flight { pub(crate) wire:[u8;52], pub(crate) used:usize, pub(crate) route:Route }
impl Flight {
    pub closed spec fn bytes(&self)->Seq<u8> {self.wire@}
    pub closed spec fn sent(&self)->nat {self.used as nat}
    pub closed spec fn owner(&self)->Route {self.route}
    pub fn address(&self)->(r:Route) ensures r==self.owner(){self.route}
    pub fn fragment(&self,count:usize)->(v:Vec<u8>)
        requires self.sent()+count<=52,
        ensures v@==self.bytes().subrange(self.sent() as int,self.sent()+count),
    {
        let mut v=Vec::new();
        v.extend_from_slice(&self.wire[self.used..self.used+count]);
        v
    }
    pub fn consume(&mut self,count:usize)
        requires old(self).sent()+count<=52,
        ensures final(self).sent()==old(self).sent()+count, final(self).bytes()==old(self).bytes(),
            final(self).owner()==old(self).owner(),
    { self.used+=count; }
    pub fn position(&self)->(n:usize) ensures n==self.sent(){self.used}
}
pub proof fn denotation<P:Primitives>(s:Seq<u8>,e:Seq<u8>,binding:Seq<u8>,first:Seq<u8>,reply:Seq<u8>,
    ck1:Seq<u8>,h1:Seq<u8>,ck2:Seq<u8>,h2:Seq<u8>)
    requires nk::read_relation::<P>(nk::protocol_model(),initial_hash::<P>(s,binding),s,first,ck1,h1),
        nk::write_relation::<P>(ck1,h1,e,first.take(32),reply,ck2,h2),
    ensures make::<P>(s,e,binding,first)==Some(reply),
{}
// This API consumes only the local simulator keys, binding, observed first message and route.
pub fn generate<P:Primitives>(p:&mut P,static_seed:&[u8;32],ephemeral_seed:&[u8;32],
    binding:&[u8;32],first:&[u8],owner:Route)->(out:Option<Flight>)
    ensures match out {
        Some(f)=>{let calculated=make::<P>(static_seed@,ephemeral_seed@,binding@,first@);
            calculated.is_some() && f.bytes()==framed(calculated.unwrap()) && f.sent()==0 && f.owner()==owner},
        None=>make::<P>(static_seed@,ephemeral_seed@,binding@,first@).is_none()
    },
{
    let secret=p.import(static_seed);
    let public=p.public(&secret);
    let mut state=nk::initialize(p,binding,&public);
    let peer=match nk::read_handshake(p,&mut state,&secret,first) {Some(x)=>x,None=>return None};
    let e=p.import(ephemeral_seed);
    let ghost ck1=state.chaining();let ghost h1=state.transcript();
    let mut second=[0u8;48];
    if !nk::write_handshake(p,&mut state,&e,&peer,&mut second){return None;}
    proof {denotation::<P>(static_seed@,ephemeral_seed@,binding@,first@,second@,ck1,h1,state.chaining(),state.transcript());}
    let mut wire=[0u8;52];
    crate::offer::write_word(&mut wire,0,48);
    wire[4..].copy_from_slice(&second);
    assert(wire@ =~= framed(second@));
    Some(Flight{wire,used:0,route:owner})
}
pub fn source<P:Primitives>(mut p:P,static_seed:&[u8;32],binding:&[u8;32],first:&[u8],second:&mut[u8;48],
    picked:&mut Ghost<Option<Seq<u8>>>)->(channel:Option<nk::Channel<P>>)
    ensures channel matches Some(c) ==> {
        &&& final(picked)@.is_some()
        &&& make::<P>(static_seed@,final(picked)@.unwrap(),binding@,first@)==Some(final(second)@)
        &&& c.transcript()==seq![first@,final(second)@] && c.session().key@==P::public_model(static_seed@)
            && c.session().binding==*binding
    },
{
    let secret=p.import(static_seed);let responder=nk::responder(p,secret,binding);
    let result=nk::finish_recorded(responder,first,second,picked);
    proof{if result.is_some(){
        let e= picked@.unwrap();let s=static_seed@;let h=initial_hash::<P>(s,binding@);
        let (c1,h1,c2,h2)=choose|c1:Seq<u8>,h1:Seq<u8>,c2:Seq<u8>,h2:Seq<u8>|
            nk::read_relation::<P>(nk::protocol_model(),h,s,first@,c1,h1)
            && nk::write_relation::<P>(c1,h1,e,first@.take(32),second@,c2,h2);
        denotation::<P>(s,e,binding@,first@,second@,c1,h1,c2,h2);
    }}
    result
}
// Two different inputs can coincidentally generate matching prefixes. Exact
// common seed correspondence suffices, without a ciphertext-equality premise.
pub fn paired<P:Primitives>(model:&mut P,endpoint:P,s:&[u8;32],e:&[u8;32],binding:&[u8;32],first:&[u8],
    owner:Route,reported:&mut[u8;48],picked:&mut Ghost<Option<Seq<u8>>>)->(out:(Option<Flight>,Option<nk::Channel<P>>))
    ensures out.1.is_some() && final(picked)@==Some(e@) ==>
        out.0.is_some() && out.0.unwrap().bytes()==framed(final(reported)@) && out.0.unwrap().owner()==owner,
{
    let candidate=generate(model,s,e,binding,first,owner);
    let actual=source(endpoint,s,binding,first,reported,picked);
    (candidate,actual)
}
}
}
