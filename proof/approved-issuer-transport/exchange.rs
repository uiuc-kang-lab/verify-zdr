use alloc::vec;
use vstd::prelude::*;
use crate::{client, composition::Transport, noise_nk as nk, policy, server};

verus! {

pub struct Pair<K:nk::Primitives> {
    client:client::Established<nk::Channel<K>>,
    service:nk::Channel<K>,
    offer:Ghost<Seq<u8>>,
}

impl<K:nk::Primitives> Pair<K> {
    pub closed spec fn client_channel(&self)->nk::Channel<K> { self.client.transport() }
    pub closed spec fn service_channel(&self)->nk::Channel<K> { self.service }

    pub closed spec fn offer(&self)->Seq<u8> { self.offer@ }
    pub closed spec fn approval(&self)->client::Approval { self.client.approval() }

    pub open spec fn linked(&self)->bool {
        let c=self.client_channel();
        let s=self.service_channel();
        &&& crate::handshake::matching(c,s)
        &&& c.send_key()==s.receive_key()
        &&& s.send_key()==c.receive_key()
    }

    pub proof fn first_record(&self,from_client:bool,cipher:Seq<u8>,plain:Seq<u8>)
        requires self.linked(),
            ({
                let sender=if from_client { self.client_channel() } else { self.service_channel() };
                let k=sender.send_key();
                sender.outgoing(cipher,plain) &&
                K::open_model(k,0,Seq::empty(),K::seal_model(k,0,Seq::empty(),plain))==Some(plain)
            }),
        ensures (if from_client { self.service_channel() } else { self.client_channel() }).incoming(cipher)==Some(plain),
    {
        self.client_channel().packet_operations(cipher,plain);
        self.service_channel().packet_operations(cipher,plain);
    }
}

pub fn connect<K:nk::Primitives,C:client::Primitives<Handshake=nk::Handshake<K>>,
    S:server::Primitives<Handshake=nk::Handshake<K>>>(client:&mut C,service:&mut S,
    policy:policy::Policy,nonce:&[u8;32],deployment:&[[u8;32];4],request:u32,response:u32)
    ->(result:Option<Pair<K>>)
    requires nk::dh_agreement::<K>(),forall|bytes:Seq<u8>| #[trigger] C::digest(bytes)==S::digest(bytes),
    ensures result matches Some(pair) ==> pair.linked()
        && client::approval_matches::<C>(policy,pair.offer(),nonce,pair.approval())
        && pair.approval().deployment==*deployment
        && pair.approval().max_request==request && pair.approval().max_response==response
        && S::issued(pair.offer().subrange(176,pair.offer().len() as int),pair.service_channel().session().binding),
{
    let started=server::start(service,nonce,deployment,request,response)?;
    let mut offer=vec![0u8;started.offer_length()];
    if !started.encode(&mut offer) { return None; }
    let mut first=[0u8;48];
    let accepted=client::approve(client,policy,nonce,&offer,&mut first)?;
    proof {
        server::offered_binding::<S>(started,nonce,deployment,request,response,offer@);
        client::accepted_binding::<C>(policy,offer@,nonce,accepted,first@);
        assert(accepted.approval().deployment@[0]@ =~= deployment@[0]@);
        assert(accepted.approval().deployment@[1]@ =~= deployment@[1]@);
        assert(accepted.approval().deployment@[2]@ =~= deployment@[2]@);
        assert(accepted.approval().deployment@[3]@ =~= deployment@[3]@);
        assert forall|i:int| 0<=i<4 implies #[trigger] accepted.approval().deployment@[i]==deployment@[i] by {
            assert(accepted.approval().deployment@[i] =~= deployment@[i]);
        }
        assert(accepted.approval().deployment@ =~= deployment@);
        assert(accepted.approval().deployment =~= *deployment);
        assert(policy.deployment@ =~= deployment@);
        assert(accepted.session().key@ =~= started.session().key@);
        assert(accepted.session().key =~= started.session().key);
        assert(*policy.deployment =~= *deployment);
        assert(accepted.session().binding==started.session().binding);
        assert(accepted.session()==started.session());
    }
    let mut second=[0u8;48];
    let (s,_,_)=started.finish(&first,&mut second)?;
    let c=accepted.finish(&second)?;
    proof { c.endpoint_binding(); nk::matching_keys(c.transport(),s); }
    Some(Pair { client:c,service:s,offer:Ghost(offer@) })
}

}
