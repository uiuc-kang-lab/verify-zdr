// These aliases contain only standard integers, bytes, Option, Result and Seq.
// This module is verified independently on both nominal boundary crate families.
use vstd::prelude::*;
use confined_boundary::{composition::Handler,noise_nk::Primitives,nitro_client::Initiator};
use crate::{bank_view::{Bank,Common},dispatch::{Action,Phase,Public},joint as j};
verus! {
pub type Address=(usize,usize);
pub type View=(Address,Seq<u8>,Seq<u8>);
pub type Recipient=(Address,Option<Option<Seq<u8>>>);
pub type Round=(Seq<u8>,View,Seq<Recipient>);
pub type Word=Seq<Round>;
pub type Observation<V>=(Seq<V>,Option<Word>);
pub type HostWord=Seq<(Seq<u8>,View)>;
pub type Command=(Address,Result<usize,bool>);
pub type Family<V>=(spec_fn(Seq<V>,Word)->Option<((),Seq<u8>)>,
    spec_fn(Seq<V>,HostWord,Seq<u8>)->Command,spec_fn(Seq<V>,Word)->bool);

pub open spec fn shown(v:Public)->View{(v.address,v.client,v.server)}
pub open spec fn public_(v:View)->Public{Public{address:v.0,client:v.1,server:v.2}}
pub open spec fn reply(r:j::PrivateReply)->Recipient{
    (r.address,match r.reply{j::Reply::Closed=>None,j::Reply::Connected=>Some(None),j::Reply::Record(b)=>Some(Some(b))})
}
pub open spec fn private_(r:Recipient)->j::PrivateReply{
    j::PrivateReply{address:r.0,reply:match r.1{None=>j::Reply::Closed,Some(None)=>j::Reply::Connected,Some(Some(b))=>j::Reply::Record(b)}}
}
pub open spec fn row(r:j::Round<Public>)->Round{
    (r.signal,shown(r.public),r.private.map(|_:int,p:j::PrivateReply|reply(p)))
}
pub open spec fn typed_row(r:Round)->j::Round<Public>{
    j::Round{signal:r.0,public:public_(r.1),private:r.2.map(|_:int,p:Recipient|private_(p))}
}
pub open spec fn encode(h:j::History<Public>)->Word{h.map(|_:int,r:j::Round<Public>|row(r))}
pub open spec fn decode(h:Word)->j::History<Public>{h.map(|_:int,r:Round|typed_row(r))}
pub open spec fn public_only(h:j::HostHistory<Public>)->HostWord{h.map(|_:int,r:(Seq<u8>,Public)|(r.0,shown(r.1)))}
pub open spec fn configure(c:Command)->Action{
    Action{address:c.0,phase:match c.1{Ok(k)=>Phase::Checkpoint(k),Err(s)=>Phase::Finish(s)}}
}
pub open spec fn directive(a:Action)->Command{(a.address,match a.phase{Phase::Checkpoint(k)=>Ok(k),Phase::Finish(s)=>Err(s)})}
pub open spec fn observer<V>(f:Family<V>)->Common<V>{
    Common{env:|z,h|(f.0)(z,encode(h)),host:|z,h,s|configure((f.1)(z,public_only(h),s)),
        test:|z,h|(f.2)(z,encode(h))}
}
proof fn one(r:j::Round<Public>,v:Round)
    ensures typed_row(row(r))==r,row(typed_row(v))==v,
{
    assert(typed_row(row(r)).private =~= r.private);
    assert(row(typed_row(v)).2 =~= v.2);
}
pub proof fn lossless(h:j::History<Public>,v:Word,a:Action,c:Command)
    ensures decode(encode(h))==h,encode(decode(v))==v,configure(directive(a))==a,directive(configure(c))==c,
        public_only(j::host_history(h))==encode(h).map(|_:int,r:Round|(r.0,r.1)),
{
    assert forall|i:int|0<=i<h.len() implies #[trigger] decode(encode(h))[i]==h[i] by {one(h[i],row(h[i]));}
    assert(decode(encode(h)) =~= h);
    assert forall|i:int|0<=i<v.len() implies #[trigger] encode(decode(v))[i]==v[i] by {one(typed_row(v[i]),v[i]);}
    assert(encode(decode(v)) =~= v);
    assert(public_only(j::host_history(h)) =~= encode(h).map(|_:int,r:Round|(r.0,r.1)));
}
pub proof fn cut(h:j::History<Public>,i:int) requires 0<=i<=h.len(),
    ensures encode(h.take(i))==encode(h).take(i),
{assert(encode(h.take(i)) =~= encode(h).take(i));}
pub proof fn outer<V,P:Primitives,N:Initiator,H:Handler>(y:Bank<V,P,N,H>,f:Family<V>)
    ensures y.vote(observer(f))==if (f.2)(y.prefix,encode(y.history(observer(f)))){1nat}else{0nat},
{}
}
