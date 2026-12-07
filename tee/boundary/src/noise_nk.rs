//! Fixed-profile Noise NK scheduling over separately specified cryptographic primitives.
use vstd::prelude::*;
use crate::{composition::{Transport,Failure},handshake::{Session,Endpoint,Crypto},freshness::Nonces};
verus! {
pub trait Secret {
    spec fn view(&self) -> Seq<u8>;
    fn bytes(&self) -> (bytes: &[u8;32]) ensures bytes@ == self.view();
}
/// Contracts are the actual SHA-256, X25519 and ChaCha20-Poly1305 operations,
/// not a confidentiality/authentication oracle. Their native implementations
/// and sampled-seed distribution remain separate obligations.
pub trait Primitives {
    type Secret: Secret;
    spec fn sha(input: Seq<u8>) -> Seq<u8>;
    spec fn public_model(secret: Seq<u8>) -> Seq<u8>;
    spec fn dh_model(secret: Seq<u8>, peer: Seq<u8>) -> Option<Seq<u8>>;
    spec fn seal_model(key: Seq<u8>, nonce: u64, ad: Seq<u8>, plain: Seq<u8>) -> Seq<u8>;
    spec fn open_model(key: Seq<u8>, nonce: u64, ad: Seq<u8>, cipher: Seq<u8>) -> Option<Seq<u8>>;
    fn import(&mut self, bytes: &[u8;32]) -> (s: Self::Secret) ensures s.view() == bytes@;
    fn generate(&mut self) -> (s: Option<Self::Secret>) ensures s is Some ==> s->Some_0.view().len() == 32;
    fn hash(&mut self, left: &[u8], right: &[u8]) -> (s: Self::Secret)
        ensures s.view() == Self::sha(left@ + right@), s.view().len() == 32;
    fn public(&mut self, secret: &Self::Secret) -> (key: [u8;32])
        ensures key@ == Self::public_model(secret.view());
    fn dh(&mut self, secret: &Self::Secret, peer: &[u8;32]) -> (s: Option<Self::Secret>)
        ensures match s {Some(v) => Self::dh_model(secret.view(), peer@) == Some(v.view()) && v.view().len() == 32,
            None => Self::dh_model(secret.view(), peer@) is None};
    fn seal(&mut self, key: &Self::Secret, nonce: u64, ad: &[u8], plain: &[u8], output: &mut [u8]) -> (n: usize)
        requires plain.len() <= 65519, old(output).len() >= plain.len() + 16,
        ensures n == plain.len() + 16, final(output).len() == old(output).len(),
            final(output)@.take(n as int) == Self::seal_model(key.view(), nonce, ad@, plain@);
    fn open(&mut self, key: &Self::Secret, nonce: u64, ad: &[u8], cipher: &[u8], output: &mut [u8]) -> (n: Option<usize>)
        requires 16 <= cipher.len() <= 65535, old(output).len() >= cipher.len() - 16,
        ensures final(output).len() == old(output).len(),
            match n {Some(n) => n == cipher.len()-16 && Self::open_model(key.view(),nonce,ad@,cipher@) == Some(final(output)@.take(n as int)),
            None => Self::open_model(key.view(),nonce,ad@,cipher@) is None};
    fn wipe(&mut self, bytes: &mut [u8])
        ensures final(bytes).len() == old(bytes).len(), forall|i:int| 0 <= i < final(bytes).len() ==> final(bytes)@[i] == 0;
}

pub open spec fn pad(key: Seq<u8>, byte: u8) -> Seq<u8> {
    Seq::new(64, |i:int| if i < 32 { key[i] ^ byte } else { byte })
}
pub open spec fn hmac_model<P:Primitives>(key: Seq<u8>, data: Seq<u8>) -> Seq<u8> {
    P::sha(pad(key,0x5c) + P::sha(pad(key,0x36) + data))
}
pub open spec fn hkdf_first<P:Primitives>(ck: Seq<u8>, input: Seq<u8>) -> Seq<u8> {
    hmac_model::<P>(hmac_model::<P>(ck,input), seq![1u8])
}
pub open spec fn hkdf_second<P:Primitives>(ck: Seq<u8>, input: Seq<u8>) -> Seq<u8> {
    hmac_model::<P>(hmac_model::<P>(ck,input), hkdf_first::<P>(ck,input).push(2u8))
}

pub fn generate_keypair<P:Primitives>(p:&mut P)->(result:Option<(P::Secret,[u8;32])>)
    ensures match result {Some((secret,key))=>key@==P::public_model(secret.view()),None=>true},
{
    let private=match p.generate() {Some(s)=>s,None=>return None};
    let public=p.public(&private); Some((private,public))
}

pub fn hmac<P:Primitives>(p:&mut P, key:&P::Secret, data:&[u8]) -> (out:P::Secret)
    ensures out.view() == hmac_model::<P>(key.view(),data@), out.view().len() == 32,
{
    let bytes=key.bytes();
    let mut inner=[0x36u8;64]; let mut outer=[0x5cu8;64]; let mut i=0usize;
    while i<32
        invariant i<=32, bytes@==key.view(),
            forall|j:int| 0<=j<64 ==> inner@[j] == if j<i {key.view()[j]^0x36u8} else {0x36u8},
            forall|j:int| 0<=j<64 ==> outer@[j] == if j<i {key.view()[j]^0x5cu8} else {0x5cu8},
        decreases 32-i,
    { inner[i]=bytes[i]^0x36u8; outer[i]=bytes[i]^0x5cu8; i+=1; }
    proof { assert(inner@ =~= pad(key.view(),0x36)); assert(outer@ =~= pad(key.view(),0x5c)); }
    let digest=p.hash(&inner,data); let out=p.hash(&outer,digest.bytes());
    p.wipe(&mut inner); p.wipe(&mut outer); out
}
pub fn hkdf<P:Primitives>(p:&mut P, ck:&P::Secret, input:&[u8]) -> (out:(P::Secret,P::Secret))
    ensures out.0.view() == hkdf_first::<P>(ck.view(),input@),
        out.1.view() == hkdf_second::<P>(ck.view(),input@), out.0.view().len()==32, out.1.view().len()==32,
{
    let extracted=hmac(p,ck,input); let one=[1u8];
    proof { assert(one@ =~= seq![1u8]); }
    let first=hmac(p,&extracted,&one);
    let mut second_input=[0u8;33]; second_input[..32].copy_from_slice(first.bytes()); second_input[32]=2;
    proof { assert(second_input@ =~= first.view().push(2u8)); }
    let second=hmac(p,&extracted,&second_input); p.wipe(&mut second_input); (first,second)
}

pub fn protocol_name() -> (bytes:[u8;32])
    ensures bytes@ == seq![78u8,111u8,105u8,115u8,101u8,95u8,78u8,75u8,95u8,50u8,53u8,53u8,49u8,57u8,95u8,67u8,104u8,97u8,67u8,104u8,97u8,80u8,111u8,108u8,121u8,95u8,83u8,72u8,65u8,50u8,53u8,54u8],
{ [78,111,105,115,101,95,78,75,95,50,53,53,49,57,95,67,104,97,67,104,97,80,111,108,121,95,83,72,65,50,53,54] }

pub struct Symmetric<S:Secret> { ck:S,h:S }
impl<S:Secret> Symmetric<S> {
    pub closed spec fn chaining(&self)->Seq<u8> {self.ck.view()}
    pub closed spec fn transcript(&self)->Seq<u8> {self.h.view()}
}
pub fn initialize<P:Primitives>(p:&mut P,prologue:&[u8],remote:&[u8;32]) -> (s:Symmetric<P::Secret>)
    ensures s.chaining() == protocol_model(), s.transcript() == P::sha(P::sha(protocol_model()+prologue@)+remote@),
{
    let name=protocol_name(); let ck=p.import(&name); let h=p.hash(&name,prologue); let h=p.hash(h.bytes(),remote);
    Symmetric {ck,h}
}
pub open spec fn protocol_model()->Seq<u8> { seq![78u8,111u8,105u8,115u8,101u8,95u8,78u8,75u8,95u8,50u8,53u8,53u8,49u8,57u8,95u8,67u8,104u8,97u8,67u8,104u8,97u8,80u8,111u8,108u8,121u8,95u8,83u8,72u8,65u8,50u8,53u8,54u8] }

pub fn nonzero(bytes:&[u8;32])->(ok:bool)
    ensures ok == (exists|i:int| 0<=i<32 && bytes@[i]!=0),
{
    let mut combined=0u8; let mut i=0usize;
    while i<32
        invariant i<=32, (combined!=0)==(exists|j:int| 0<=j<i && bytes@[j]!=0),
        decreases 32-i,
    {
        let ghost before=combined; let byte=bytes[i]; combined|=byte;
        proof {assert((before|byte)!=0 == (before!=0 || byte!=0)) by(bit_vector);}
        i+=1;
    }
    combined!=0
}

pub open spec fn write_relation<P:Primitives>(ck:Seq<u8>,h:Seq<u8>,secret:Seq<u8>,peer:Seq<u8>,packet:Seq<u8>,nextck:Seq<u8>,nexth:Seq<u8>)->bool {
    exists|shared:Seq<u8>| P::dh_model(secret,peer)==Some(shared)
      && (exists|i:int| 0<=i<32 && shared[i]!=0)
      && nextck==hkdf_first::<P>(ck,shared)
      && packet==P::public_model(secret)+P::seal_model(hkdf_second::<P>(ck,shared),0,P::sha(h+P::public_model(secret)),Seq::empty())
      && nexth==P::sha(P::sha(h+P::public_model(secret))+packet.subrange(32,48))
}
pub fn write_handshake<P:Primitives>(p:&mut P,state:&mut Symmetric<P::Secret>,secret:&P::Secret,peer:&[u8;32],output:&mut[u8;48])->(ok:bool)
    ensures ok == (exists|shared:Seq<u8>| P::dh_model(secret.view(),peer@)==Some(shared)
        && (exists|j:int| 0<=j<32 && shared[j]!=0)),
        ok ==> write_relation::<P>(old(state).chaining(),old(state).transcript(),secret.view(),peer@,final(output)@,final(state).chaining(),final(state).transcript()),
{
    let public=p.public(secret); let h=p.hash(state.h.bytes(),&public);
    let shared=match p.dh(secret,peer) {Some(v)=>v,None=>return false};
    if !nonzero(shared.bytes()) {return false;}
    let (ck,key)=hkdf(p,&state.ck,shared.bytes()); let mut tag=[0u8;16];
    let empty=[0u8;0]; proof {assert(empty@ =~= Seq::<u8>::empty());}
    p.seal(&key,0,h.bytes(),&empty,&mut tag); proof {assert(tag@.take(16) =~= tag@);}
    let h=p.hash(h.bytes(),&tag);
    output[..32].copy_from_slice(&public); output[32..].copy_from_slice(&tag);
    proof { assert(output@ =~= public@+tag@); assert(output@.subrange(32,48) =~= tag@); }
    *state=Symmetric {ck,h}; true
}

pub open spec fn read_relation<P:Primitives>(ck:Seq<u8>,h:Seq<u8>,secret:Seq<u8>,packet:Seq<u8>,nextck:Seq<u8>,nexth:Seq<u8>)->bool {
    &&& packet.len()==48
    &&& exists|shared:Seq<u8>| P::dh_model(secret,packet.take(32))==Some(shared)
      && (exists|i:int| 0<=i<32 && shared[i]!=0)
      && nextck==hkdf_first::<P>(ck,shared)
      && P::open_model(hkdf_second::<P>(ck,shared),0,P::sha(h+packet.take(32)),packet.subrange(32,48))==Some(Seq::empty())
      && nexth==P::sha(P::sha(h+packet.take(32))+packet.subrange(32,48))
}
pub open spec fn accepts_packet<P:Primitives>(ck:Seq<u8>,h:Seq<u8>,secret:Seq<u8>,packet:Seq<u8>)->bool {
    packet.len()==48 && exists|shared:Seq<u8>| P::dh_model(secret,packet.take(32))==Some(shared)
        && (exists|j:int| 0<=j<32 && shared[j]!=0)
        && P::open_model(hkdf_second::<P>(ck,shared),0,P::sha(h+packet.take(32)),packet.subrange(32,48))==Some(Seq::empty())
}
pub fn read_handshake<P:Primitives>(p:&mut P,state:&mut Symmetric<P::Secret>,secret:&P::Secret,packet:&[u8])->(peer:Option<[u8;32]>)
    ensures (peer is Some) == accepts_packet::<P>(old(state).chaining(),old(state).transcript(),secret.view(),packet@),
        match peer {Some(peer)=>peer@==packet@.take(32)
        && read_relation::<P>(old(state).chaining(),old(state).transcript(),secret.view(),packet@,final(state).chaining(),final(state).transcript()),None=>true},
{
    if packet.len()!=48 {return None;}
    let mut peer=[0u8;32]; peer.copy_from_slice(&packet[..32]); let h=p.hash(state.h.bytes(),&peer);
    let shared=match p.dh(secret,&peer) {Some(v)=>v,None=>return None};
    if !nonzero(shared.bytes()) {return None;}
    let (ck,key)=hkdf(p,&state.ck,shared.bytes()); let mut empty=[0u8;0];
    match p.open(&key,0,h.bytes(),&packet[32..],&mut empty) {Some(0)=>{},_=>return None};
    proof {assert(empty@.take(0) =~= Seq::<u8>::empty());}
    let h=p.hash(h.bytes(),&packet[32..]); *state=Symmetric {ck,h}; Some(peer)
}

pub struct Keys<S:Secret> {send:S,receive:S}
impl<S:Secret> Keys<S> {
    pub closed spec fn sending(&self)->Seq<u8>{self.send.view()}
    pub closed spec fn receiving(&self)->Seq<u8>{self.receive.view()}
}
pub fn split<P:Primitives>(p:&mut P,state:Symmetric<P::Secret>,initiator:bool)->(keys:Keys<P::Secret>)
    ensures keys.sending()==if initiator {hkdf_first::<P>(state.chaining(),Seq::empty())} else {hkdf_second::<P>(state.chaining(),Seq::empty())},
        keys.receiving()==if initiator {hkdf_second::<P>(state.chaining(),Seq::empty())} else {hkdf_first::<P>(state.chaining(),Seq::empty())},
{
    let (first,second)=hkdf(p,&state.ck,&[]);
    if initiator {Keys {send:first,receive:second}} else {Keys {send:second,receive:first}}
}


/// Each direction is permanently consumed before its native AEAD call. Error
/// returns poison both directions and clear a caller-provided plaintext buffer.
pub struct Channel<P:Primitives> {
    p:P, keys:Keys<P::Secret>, sent:bool,received:bool,failed:bool,
    session:Session, endpoint:Endpoint, first:[u8;48],second:[u8;48],
    sent_log:Ghost<Seq<Seq<u8>>>,received_log:Ghost<Seq<Seq<u8>>>,
    open_count:Ghost<nat>,seal_count:Ghost<nat>,
}
impl<P:Primitives> Channel<P> {
    pub closed spec fn send_key(&self)->Seq<u8>{self.keys.sending()}
    pub closed spec fn receive_key(&self)->Seq<u8>{self.keys.receiving()}
    pub closed spec fn failed(&self)->bool {self.failed}
    pub closed spec fn send_used(&self)->bool {self.sent}
    pub closed spec fn receive_used(&self)->bool {self.received}
    pub fn open_once(&mut self,ciphertext:&[u8],plaintext:&mut[u8])->(result:Result<usize,Failure>)
        ensures final(self).session()==old(self).session(),final(self).endpoint()==old(self).endpoint(),
            final(self).transcript()==old(self).transcript(),final(plaintext).len()==old(plaintext).len(),
            final(self).send_key()==old(self).send_key(),final(self).receive_key()==old(self).receive_key(),
            final(self).sent()==old(self).sent(),final(self).send_used()==old(self).send_used(),final(self).receive_used(),
            final(self).open_calls()==old(self).open_calls()+1,final(self).seal_calls()==old(self).seal_calls(),
            match result {Ok(n)=>n<=final(plaintext).len() && !old(self).failed() && !old(self).receive_used()
              && old(self).incoming(ciphertext@)==Some(final(plaintext)@.take(n as int))
              && final(self).received()==old(self).received().push(final(plaintext)@.take(n as int)),
              Err(_)=>final(self).received()==old(self).received() && final(self).failed()
                && forall|i:int| 0<=i<final(plaintext).len() ==> final(plaintext)@[i]==0},
    {
        let used=self.received; self.received=true;
        proof {self.open_count=Ghost(self.open_count@+1);}
        if used || self.failed || ciphertext.len()<16 || ciphertext.len()>65535 || plaintext.len()<ciphertext.len()-16 {
            self.failed=true; self.p.wipe(plaintext); return Err(Failure::Crypto);
        }
        let empty=[0u8;0]; proof {assert(empty@ =~= Seq::<u8>::empty());}
        match self.p.open(&self.keys.receive,0,&empty,ciphertext,plaintext) {
            Some(n)=> {proof {self.received_log=Ghost(self.received_log@.push(plaintext@.take(n as int)));} Ok(n)},
            None=> {self.failed=true;self.p.wipe(plaintext);Err(Failure::Crypto)},
        }
    }
    pub fn seal_once(&mut self,plaintext:&[u8],ciphertext:&mut[u8])->(result:Result<usize,Failure>)
        ensures final(self).session()==old(self).session(),final(self).endpoint()==old(self).endpoint(),
            final(self).transcript()==old(self).transcript(),final(ciphertext).len()==old(ciphertext).len(),
            final(self).send_key()==old(self).send_key(),final(self).receive_key()==old(self).receive_key(),
            final(self).received()==old(self).received(),final(self).receive_used()==old(self).receive_used(),final(self).send_used(),
            final(self).seal_calls()==old(self).seal_calls()+1,final(self).open_calls()==old(self).open_calls(),
            match result {Ok(n)=>n<=final(ciphertext).len() && !old(self).failed() && !old(self).send_used()
              && old(self).outgoing(final(ciphertext)@.take(n as int),plaintext@)
              && final(self).sent()==old(self).sent().push(plaintext@),
              Err(_)=>final(self).sent()==old(self).sent() && final(self).failed()},
    {
        let used=self.sent; self.sent=true;
        proof {self.seal_count=Ghost(self.seal_count@+1);}
        if used || self.failed || plaintext.len()>65519 || ciphertext.len()<plaintext.len()+16 {
            self.failed=true; return Err(Failure::Crypto);
        }
        let empty=[0u8;0]; proof {assert(empty@ =~= Seq::<u8>::empty());}
        let n=self.p.seal(&self.keys.send,0,&empty,plaintext,ciphertext);
        proof {self.sent_log=Ghost(self.sent_log@.push(plaintext@));} Ok(n)
    }
}
impl<P:Primitives> Transport for Channel<P> {
    closed spec fn session(&self)->Session {self.session}
    closed spec fn endpoint(&self)->Endpoint {self.endpoint}
    closed spec fn transcript(&self)->Seq<Seq<u8>> {seq![self.first@,self.second@]}
    closed spec fn incoming(&self,c:Seq<u8>)->Option<Seq<u8>> {P::open_model(self.keys.receiving(),0,Seq::empty(),c)}
    closed spec fn outgoing(&self,c:Seq<u8>,p:Seq<u8>)->bool {c==P::seal_model(self.keys.sending(),0,Seq::empty(),p)}
    closed spec fn received(&self)->Seq<Seq<u8>> {self.received_log@}
    closed spec fn sent(&self)->Seq<Seq<u8>> {self.sent_log@}
    fn open(&mut self,ciphertext:&[u8],plaintext:&mut[u8])->(result:Result<usize,Failure>) {self.open_once(ciphertext,plaintext)}
    fn seal(&mut self,plaintext:&[u8],ciphertext:&mut[u8])->(result:Result<usize,Failure>) {self.seal_once(plaintext,ciphertext)}
}
impl<P:Primitives> Nonces for Channel<P> {
    closed spec fn send_counter(&self)->u64 {if self.sent {1} else {0}}
    closed spec fn receive_counter(&self)->u64 {if self.received {1} else {0}}
    closed spec fn open_calls(&self)->nat {self.open_count@}
    closed spec fn seal_calls(&self)->nat {self.seal_count@}
    fn sending_nonce(&self)->(n:u64) {if self.sent {1} else {0}}
    fn receiving_nonce(&self)->(n:u64) {if self.received {1} else {0}}
    fn decrypt(&mut self,ciphertext:&[u8],plaintext:&mut[u8])->(result:Result<usize,Failure>) {self.open_once(ciphertext,plaintext)}
    fn encrypt(&mut self,plaintext:&[u8],ciphertext:&mut[u8])->(result:Result<usize,Failure>) {self.seal_once(plaintext,ciphertext)}
}

fn channel<P:Primitives>(p:P,keys:Keys<P::Secret>,session:Session,endpoint:Endpoint,first:[u8;48],second:[u8;48])->(c:Channel<P>)
    ensures c.send_key()==keys.sending(),c.receive_key()==keys.receiving(),
        c.session()==session,c.endpoint()==endpoint,c.transcript()==seq![first@,second@],
        c.sent()==Seq::<Seq<u8>>::empty(),c.received()==Seq::<Seq<u8>>::empty(),
        c.send_counter()==0,c.receive_counter()==0,!c.failed(),!c.send_used(),!c.receive_used(),
{
    Channel {p,keys,session,endpoint,first,second,sent:false,received:false,failed:false,
      sent_log:Ghost(Seq::empty()),received_log:Ghost(Seq::empty()),open_count:Ghost(0),seal_count:Ghost(0)}
}

pub struct Initiator<P:Primitives> {p:P,state:Symmetric<P::Secret>,ephemeral:P::Secret,session:Session,first:[u8;48]}
impl<P:Primitives> Initiator<P> {
    pub closed spec fn session(&self)->Session {self.session}
    pub closed spec fn chaining(&self)->Seq<u8>{self.state.chaining()}
    pub closed spec fn transcript_hash(&self)->Seq<u8>{self.state.transcript()}
    pub closed spec fn ephemeral(&self)->Seq<u8>{self.ephemeral.view()}
    pub closed spec fn first(&self)->Seq<u8>{self.first@}
}
pub fn initiate<P:Primitives>(mut p:P,key:&[u8;32],binding:&[u8;32],first:&mut[u8;48])->(result:Option<Initiator<P>>)
    ensures match result {Some(i)=>i.session()==Session {key:*key,binding:*binding} && i.first()==final(first)@
      && write_relation::<P>(protocol_model(),P::sha(P::sha(protocol_model()+binding@)+key@),i.ephemeral(),key@,final(first)@,i.chaining(),i.transcript_hash()),None=>true},
{
    let ephemeral=match p.generate(){Some(e)=>e,None=>return None};
    let mut state=initialize(&mut p,binding,key);
    if !write_handshake(&mut p,&mut state,&ephemeral,key,first) {return None;}
    Some(Initiator {p,state,ephemeral,session:Session {key:*key,binding:*binding},first:*first})
}
pub fn finish_initiator<P:Primitives>(mut i:Initiator<P>,second:&[u8])->(result:Option<Channel<P>>)
    ensures match result {Some(c)=>c.session()==i.session() && c.endpoint()==Endpoint::Client
      && c.transcript()==seq![i.first(),second@] && c.sent()==Seq::<Seq<u8>>::empty() && c.received()==Seq::<Seq<u8>>::empty()
      && c.send_counter()==0 && c.receive_counter()==0
      && exists|ck:Seq<u8>,h:Seq<u8>| read_relation::<P>(i.chaining(),i.transcript_hash(),i.ephemeral(),second@,ck,h)
         && c.send_key()==hkdf_first::<P>(ck,Seq::empty()) && c.receive_key()==hkdf_second::<P>(ck,Seq::empty()),None=>true},
{
    let ghost original=i;
    match read_handshake(&mut i.p,&mut i.state,&i.ephemeral,second) {Some(_)=>{},None=>return None};
    let mut packet=[0u8;48]; packet.copy_from_slice(second);
    let ghost ck=i.state.chaining(); let ghost h=i.state.transcript();
    let keys=split(&mut i.p,i.state,true);
    let c=channel(i.p,keys,i.session,Endpoint::Client,i.first,packet);
    proof {
        assert(c.transcript() =~= seq![original.first(),second@]);
        assert(read_relation::<P>(original.chaining(),original.transcript_hash(),original.ephemeral(),second@,ck,h));
        assert(c.send_key()==hkdf_first::<P>(ck,Seq::empty()));
        assert(c.receive_key()==hkdf_second::<P>(ck,Seq::empty()));
        assert(exists|nextck:Seq<u8>,nexth:Seq<u8>| read_relation::<P>(original.chaining(),original.transcript_hash(),original.ephemeral(),second@,nextck,nexth)
            && c.send_key()==hkdf_first::<P>(nextck,Seq::empty()) && c.receive_key()==hkdf_second::<P>(nextck,Seq::empty()));
    }
    Some(c)
}
pub struct Responder<P:Primitives> {p:P,state:Symmetric<P::Secret>,private:P::Secret,session:Session}
impl<P:Primitives> Responder<P> {
    pub closed spec fn session(&self)->Session {self.session}
    pub closed spec fn chaining(&self)->Seq<u8>{self.state.chaining()}
    pub closed spec fn transcript_hash(&self)->Seq<u8>{self.state.transcript()}
    pub closed spec fn private(&self)->Seq<u8>{self.private.view()}
}
pub fn responder<P:Primitives>(mut p:P,private:P::Secret,binding:&[u8;32])->(r:Responder<P>)
    ensures r.session().key@==P::public_model(private.view()),r.session().binding==*binding,r.private()==private.view(),
        r.chaining()==protocol_model(),r.transcript_hash()==P::sha(P::sha(protocol_model()+binding@)+P::public_model(private.view())),
{
    let key=p.public(&private); let state=initialize(&mut p,binding,&key);
    Responder {p,state,private,session:Session {key,binding:*binding}}
}
pub fn finish_responder<P:Primitives>(mut r:Responder<P>,first:&[u8],second:&mut[u8;48])->(result:Option<Channel<P>>)
    ensures match result {Some(c)=>c.session()==r.session() && c.endpoint()==Endpoint::Server
      && c.transcript()==seq![first@,final(second)@] && c.sent()==Seq::<Seq<u8>>::empty() && c.received()==Seq::<Seq<u8>>::empty()
      && c.send_counter()==0 && c.receive_counter()==0
      && exists|ck1:Seq<u8>,h1:Seq<u8>,ephemeral:Seq<u8>,ck2:Seq<u8>,h2:Seq<u8>|
        read_relation::<P>(r.chaining(),r.transcript_hash(),r.private(),first@,ck1,h1)
        && write_relation::<P>(ck1,h1,ephemeral,first@.take(32),final(second)@,ck2,h2)
        && c.send_key()==hkdf_second::<P>(ck2,Seq::empty()) && c.receive_key()==hkdf_first::<P>(ck2,Seq::empty()),None=>true},
{
    let peer=match read_handshake(&mut r.p,&mut r.state,&r.private,first) {Some(peer)=>peer,None=>return None};
    let ephemeral=match r.p.generate(){Some(e)=>e,None=>return None};
    if !write_handshake(&mut r.p,&mut r.state,&ephemeral,&peer,second) {return None;}
    let mut packet=[0u8;48]; packet.copy_from_slice(first);
    let keys=split(&mut r.p,r.state,false); Some(channel(r.p,keys,r.session,Endpoint::Server,packet,*second))
}


/// The compatibility handshake API is implemented here as well, so callers
/// cannot bypass the typed transitions through an unverified native dispatcher.
enum Stage<P:Primitives> {
    NewInitiator(P), PendingInitiator(Initiator<P>), NewResponder(Responder<P>),
    PendingResponder(Channel<P>,[u8;48]), Established(Channel<P>), Failed,
}
pub struct Handshake<P:Primitives> {state:Stage<P>,session:Session,endpoint:Endpoint}
impl<P:Primitives> Handshake<P> {
    pub fn initiator(p:P,key:&[u8;32],binding:&[u8;32])->(h:Self)
        ensures h.session()==(Session {key:*key,binding:*binding}),h.endpoint()==Endpoint::Client,h.stage()==0,h.transcript()==Seq::<Seq<u8>>::empty(),
    {Self {state:Stage::NewInitiator(p),session:Session {key:*key,binding:*binding},endpoint:Endpoint::Client}}
    pub fn responder(p:P,private:P::Secret,binding:&[u8;32])->(h:Self)
        ensures h.session().key@==P::public_model(private.view()),h.session().binding==*binding,
            h.endpoint()==Endpoint::Server,h.stage()==0,h.transcript()==Seq::<Seq<u8>>::empty(),
    {
        let r=responder(p,private,binding); let session=r.session;
        Self {state:Stage::NewResponder(r),session,endpoint:Endpoint::Server}
    }
}
impl<P:Primitives> Crypto for Handshake<P> {
    type Transport=Channel<P>;
    closed spec fn session(&self)->Session {self.session}
    closed spec fn endpoint(&self)->Endpoint {self.endpoint}
    closed spec fn stage(&self)->nat {
        match self.state {
            Stage::NewInitiator(_) => if self.endpoint==Endpoint::Client {0} else {3},
            Stage::PendingInitiator(i) => if self.endpoint==Endpoint::Client && i.session()==self.session {1} else {3},
            Stage::NewResponder(r) => if self.endpoint==Endpoint::Server && r.session()==self.session {0} else {3},
            Stage::PendingResponder(c,second) => if self.endpoint==Endpoint::Server && c.session()==self.session
                && c.endpoint()==Endpoint::Server && c.transcript().len()==2 && c.transcript()[1]==second@
                && c.sent()==Seq::<Seq<u8>>::empty() && c.received()==Seq::<Seq<u8>>::empty() {1} else {3},
            Stage::Established(c) => if c.session()==self.session && c.endpoint()==self.endpoint
                && c.sent()==Seq::<Seq<u8>>::empty() && c.received()==Seq::<Seq<u8>>::empty() {2} else {3},
            Stage::Failed => 3,
        }
    }
    closed spec fn transcript(&self)->Seq<Seq<u8>> {
        match self.state {
            Stage::PendingInitiator(i)=>seq![i.first()],Stage::PendingResponder(c,_)=>c.transcript().take(1),
            Stage::Established(c)=>c.transcript(),_=>Seq::empty(),
        }
    }
    closed spec fn accepts(&self,message:Seq<u8>)->bool {
        match self.state {
            Stage::PendingInitiator(i)=>exists|ck:Seq<u8>,h:Seq<u8>| read_relation::<P>(i.chaining(),i.transcript_hash(),i.ephemeral(),message,ck,h),
            Stage::NewResponder(r)=>exists|ck:Seq<u8>,h:Seq<u8>| read_relation::<P>(r.chaining(),r.transcript_hash(),r.private(),message,ck,h),
            _=>false,
        }
    }
    closed spec fn payload_length(&self,message:Seq<u8>)->nat {0}
    closed spec fn emits(&self,message:Seq<u8>)->bool {
        match self.state {
            Stage::NewInitiator(_)=>exists|e:Seq<u8>,ck:Seq<u8>,h:Seq<u8>| write_relation::<P>(protocol_model(),P::sha(P::sha(protocol_model()+self.session.binding@)+self.session.key@),e,self.session.key@,message,ck,h),
            Stage::PendingResponder(_,second)=>message==second@,
            _=>false,
        }
    }
    fn read(&mut self,message:&[u8])->(result:Result<usize,Failure>) {
        let ghost prior=*self;
        let mut state=Stage::Failed;
        core::mem::swap(&mut self.state,&mut state);
        match state {
            Stage::PendingInitiator(i)=>{
                let c=match finish_initiator(i,message){Some(c)=>c,None=>return Err(Failure::Crypto)};
                proof {
                    let (ck,h)=choose|ck:Seq<u8>,h:Seq<u8>| read_relation::<P>(i.chaining(),i.transcript_hash(),i.ephemeral(),message@,ck,h)
                       && c.send_key()==hkdf_first::<P>(ck,Seq::empty()) && c.receive_key()==hkdf_second::<P>(ck,Seq::empty());
                    assert(prior.accepts(message@));
                    assert(c.transcript() =~= prior.transcript().push(message@));
                }
                self.state=Stage::Established(c); Ok(0)
            },
            Stage::NewResponder(r)=>{
                let mut second=[0u8;48];
                let c=match finish_responder(r,message,&mut second){Some(c)=>c,None=>return Err(Failure::Crypto)};
                proof {
                    let (ck1,h1,e,ck2,h2)=choose|ck1:Seq<u8>,h1:Seq<u8>,ephemeral:Seq<u8>,ck2:Seq<u8>,h2:Seq<u8>|
                      read_relation::<P>(r.chaining(),r.transcript_hash(),r.private(),message@,ck1,h1)
                      && write_relation::<P>(ck1,h1,ephemeral,message@.take(32),second@,ck2,h2)
                      && c.send_key()==hkdf_second::<P>(ck2,Seq::empty()) && c.receive_key()==hkdf_first::<P>(ck2,Seq::empty());
                    assert(prior.accepts(message@));
                    assert(c.transcript().take(1) =~= prior.transcript().push(message@));
                }
                self.state=Stage::PendingResponder(c,second); Ok(0)
            },
            _=>Err(Failure::Crypto),
        }
    }
    fn write_empty(&mut self,message:&mut[u8;48])->(result:Result<usize,Failure>) {
        let ghost prior=*self;
        let mut state=Stage::Failed;
        core::mem::swap(&mut self.state,&mut state);
        match state {
            Stage::NewInitiator(p)=>{
                let i=match initiate(p,&self.session.key,&self.session.binding,message){Some(i)=>i,None=>return Err(Failure::Crypto)};
                proof {
                    assert(prior.emits(message@));
                    assert(message@.subrange(0,48) =~= message@);
                    assert(seq![i.first()] =~= prior.transcript().push(message@));
                }
                self.state=Stage::PendingInitiator(i); Ok(48)
            },
            Stage::PendingResponder(c,second)=>{
                message.copy_from_slice(&second);
                proof {
                    assert(message@.subrange(0,48) =~= message@);
                    assert(c.transcript() =~= prior.transcript().push(message@));
                }
                self.state=Stage::Established(c); Ok(48)
            },
            _=>Err(Failure::Crypto),
        }
    }
    fn into_transport(self)->(result:Option<Channel<P>>) {
        match self.state {Stage::Established(c)=>Some(c),_=>None}
    }
}

impl<P:Primitives> Channel<P> {
    /// Concrete interpretation of the transport relation used by the packet game.
    pub proof fn packet_operations(&self,ciphertext:Seq<u8>,plaintext:Seq<u8>)
        ensures
            self.outgoing(ciphertext,plaintext) <==>
                ciphertext == P::seal_model(self.send_key(),0,Seq::empty(),plaintext),
            self.incoming(ciphertext) == P::open_model(self.receive_key(),0,Seq::empty(),ciphertext),
    {}
}
}
