//! Public session identity recovered from the actual Context query and returned offer.
use confined_boundary::{offer,preimage,same_digest};
use ideal_port_boundary::{handshake::Session,noise_nk::{Primitives,Secret}};
use issued_inputs::Value;
use issued_outputs::{Issued,Reply};
use run_custody::Exchange;
use vstd::prelude::*;

verus! {
pub open spec fn binding<P:Primitives>(nonce:Seq<u8>,body:Seq<u8>)->Seq<u8> {
    P::sha(preimage::BINDING@+preimage::NOISE@+nonce+body.subrange(4,36)
        +P::sha(preimage::DEPLOYMENT@+body.subrange(36,164)))
}

pub open spec fn matches<P:Primitives>(session:Session,nonce:Seq<u8>,body:Seq<u8>)->bool {
    &&& offer::valid(body) && session.key@==body.subrange(4,36)
    &&& session.binding@==binding::<P>(nonce,body)
}

pub open spec fn guarded<P:Primitives>(session:Option<Session>,row:Exchange)->bool {
    row.1 matches Some(Reply::Context(_,Issued::Ready(_,w))) ==> ({
        &&& session.is_some() && row.0.value is Issue
        &&& matches::<P>(session.unwrap(),row.0.value->Issue_1,w@.skip(4))
    })
}

pub fn check<P:Primitives>(digest:&mut P,key:&[u8;32],expected:&[u8;32],nonce:&[u8;32],w:&[u8])->(ok:bool)
    ensures ok == (w.len()>=4 && matches::<P>(Session{key:*key,binding:*expected},nonce@,w@.skip(4))),
{
    if w.len()<4 {return false;}
    let body=&w[4..];
    let Some(o)=offer::decode(body) else{return false;};
    let dep=preimage::deployment(&o.deployment);
    assert(o.deployment@[0]@+o.deployment@[1]@+o.deployment@[2]@+o.deployment@[3]@ =~= body@.subrange(36,164));
    assert(dep@ =~= preimage::DEPLOYMENT@+body@.subrange(36,164));
    let dh=digest.hash(&[],&dep);
    assert(Seq::<u8>::empty()+dep@ =~= dep@);
    let input=preimage::binding(nonce,&o.key,dh.bytes());
    assert(input@ =~= preimage::BINDING@+preimage::NOISE@+nonce@+body@.subrange(4,36)+dh.view());
    let b=digest.hash(&[],&input);
    assert(Seq::<u8>::empty()+input@ =~= input@);
    assert(b.view()==binding::<P>(nonce@,body@));
    assert(body@ =~= w@.skip(4));
    same_digest(key,&o.key) && same_digest(expected,b.bytes())
}
}
