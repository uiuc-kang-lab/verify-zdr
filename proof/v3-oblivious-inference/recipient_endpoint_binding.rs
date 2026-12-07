//! Challenge- and ciphertext-bound sender authorization for the protected slot endpoint.
use confined_boundary::{attestation_acceptance as att, nitro_client::Authority, noise_nk,
    client, offer, policy, preimage, server, handshake::Endpoint};
#[cfg(verus_keep_ghost)]
use confined_boundary::composition::Transport;
use vstd::prelude::*;

verus! {
pub struct Transcript {
    pub deployment:[u8;32], pub epoch:[u8;32], pub challenge:[u8;32], pub offer:Seq<u8>,
    pub first:[u8;48], pub second:[u8;48], pub cipher:Seq<u8>,
}
pub open spec fn shape(t:Transcript)->bool {
    0<t.offer.len()<=16560 && t.cipher.len()==4505
}
pub open spec fn input(t:Transcript)->Seq<u8> {
    b"fv-zdr/recipient-slots/sender/v1\0"@+t.deployment@+t.epoch@+t.challenge@
        +offer::word_bytes(t.offer.len() as u32)+t.offer+t.first@+t.second@+t.cipher
}

proof fn fields(t:Transcript)
    requires shape(t),
    ensures ({
        let b=input(t);let k=133+t.offer.len() as int;
        &&& b.len()==4734+t.offer.len()
        &&& b.subrange(33,65)==t.deployment@ && b.subrange(65,97)==t.epoch@
        &&& b.subrange(97,129)==t.challenge@ && b.subrange(133,k)==t.offer
        &&& b.subrange(k,k+48)==t.first@ && b.subrange(k+48,k+96)==t.second@
        &&& b.skip(k+96)==t.cipher
    }),
{
    let b=input(t);let k=133+t.offer.len() as int;
    assert(b.subrange(33,65) =~= t.deployment@);
    assert(b.subrange(65,97) =~= t.epoch@);
    assert(b.subrange(97,129) =~= t.challenge@);
    assert(b.subrange(133,k) =~= t.offer);
    assert(b.subrange(k,k+48) =~= t.first@);
    assert(b.subrange(k+48,k+96) =~= t.second@);
    assert(b.skip(k+96) =~= t.cipher);
}
pub proof fn injective(a:Transcript,b:Transcript)
    requires shape(a),shape(b),input(a)==input(b),
    ensures a==b,
{
    fields(a);fields(b);
    assert(a.deployment =~= b.deployment);
    assert(a.epoch =~= b.epoch);
    assert(a.challenge =~= b.challenge);
    assert(a.first =~= b.first);
    assert(a.second =~= b.second);
}

// This adapter invokes the real Nitro evidence verifier and compares the
// supplied sender measurement and report binding before issuing a grant.
// The native encoder check supplies the exact encoded transcript preimage.
pub struct Grant { original:Ghost<Seq<u8>>,statement:Ghost<Transcript>,signed:att::Accepted,second:u64 }
impl Grant {
    pub closed spec fn document(&self)->Seq<u8> {self.original@}
    pub closed spec fn entry(&self)->Transcript {self.statement@}
    pub closed spec fn authenticated<A:Authority>(&self,a:&A,pin:[u8;32])->bool {
        &&& shape(self.entry())
        &&& att::authenticated(a,A::trust_root(),self.document(),self.second,&self.signed)
        &&& self.signed.measurement()==pin
        &&& self.signed.report_data()==A::sha256(input(self.entry()))
    }
}
pub fn authorize<A:Authority>(a:&A,pin:&[u8;32],doc:&[u8],encoded:&[u8],Ghost(t):Ghost<Transcript>)
    ->(out:Option<Grant>)
    requires shape(t),encoded@==input(t),
    ensures out matches Some(g) ==> g.authenticated(a,*pin) && g.entry()==t && g.document()==doc@,
{
    let now=match a.now(){Some(t)=>t,None=>return None};
    let signed=match att::verify(a,a.root(),doc,now){Ok(x)=>x,Err(_)=>return None};
    let claim=signed.evidence();
    if !policy::same_bytes(claim.measurement,pin) {return None;}
    let hash=a.hash256(encoded);
    if !policy::same_bytes(claim.binding,&hash) {return None;}
    proof {
        assert(signed.measurement() =~= *pin);
        assert(signed.report_data() =~= hash);
    }
    Some(Grant{original:Ghost(doc@),statement:Ghost(t),signed,second:now})
}

// A monitored issuance names the exact document returned by NSM, sender
// measurement and arguments hashed by the issuing guest. Duplicate records
// remain explicit; proving unique instances requires independent custody.
pub struct Issuance { pub signed:Seq<u8>,pub measurement:[u8;32],pub statement:Transcript }
pub closed spec fn issued<A:Authority>(e:Issuance,g:Grant)->bool {
    shape(e.statement) && e.signed==g.document() && e.measurement==g.signed.measurement()
        && A::sha256(input(e.statement))==g.signed.report_data()
}
pub proof fn provenance<A:Authority>(a:&A,pin:[u8;32],g:Grant,log:Seq<Issuance>)
    requires g.authenticated(a,pin),
    ensures ({
        ||| !exists|i:int| 0<=i<log.len() && issued::<A>(#[trigger] log[i],g)
        ||| exists|i:int| 0<=i<log.len() && issued::<A>(#[trigger] log[i],g)
                && log[i].measurement==pin && log[i].statement==g.entry()
        ||| exists|i:int| 0<=i<log.len() && issued::<A>(#[trigger] log[i],g)
                && input(log[i].statement)!=input(g.entry())
                && A::sha256(input(log[i].statement))==A::sha256(input(g.entry()))
    }),
{
    if exists|i:int| 0<=i<log.len() && issued::<A>(#[trigger] log[i],g) {
        let i=choose|i:int| 0<=i<log.len() && issued::<A>(#[trigger] log[i],g);
        if input(log[i].statement)==input(g.entry()) { injective(log[i].statement,g.entry()); }
    }
}

pub open spec fn peer_of<P:noise_nk::Primitives>(peer:noise_nk::Channel<P>,t:Transcript)->bool {
    &&& peer.endpoint()==Endpoint::Server
    &&& peer.session().key@==t.offer.subrange(4,36)
    &&& peer.transcript()==seq![t.first@,t.second@]
}

// Finish the recipient's actual issued handshake. The sender commitment
// includes this exact offer and both flights. The recipient deployment in its
// offer is independent of the sender deployment in the signed transcript.
pub fn finish<P:noise_nk::Primitives,S:server::Primitives<Handshake=noise_nk::Handshake<P>>>(
    started:server::Started<noise_nk::Handshake<P>>,first:&[u8;48],second:&mut[u8;48],
    Ghost(t):Ghost<Transcript>,Ghost(recipient):Ghost<[[u8;32];4]>)
    ->(out:Option<(noise_nk::Channel<P>,u32,u32)>)
    requires started.valid(),started.encoded(t.offer),first@==t.first@,
        server::bound::<S>(started,&t.challenge,&recipient,4480,1),
    ensures out matches Some((peer,_,_)) ==> {
        &&& final(second)@==t.second@ ==> peer_of(peer,t)
        &&& S::issued(t.offer.skip(176),peer.session().binding)
        &&& peer.session().binding==S::digest(preimage::binding_input(&t.challenge,&peer.session().key,
                &S::digest(preimage::deployment_input(&recipient))))
    },
{
    proof {
        server::offered_binding::<S>(started,&t.challenge,&recipient,4480,1,t.offer);
        assert(t.offer.skip(176) =~= t.offer.subrange(176,t.offer.len() as int));
    }
    started.finish(first,second)
}

// Open the ciphertext on the authorized transcript exactly once. Open's
// primitive relation has no plaintext argument supplied by the relay.
pub fn open<A:Authority,P:noise_nk::Primitives>(g:Grant,Ghost(a):Ghost<A>,Ghost(pin):Ghost<[u8;32]>,
    peer:&mut noise_nk::Channel<P>,cipher:&[u8],buffer:&mut[u8])
    ->(n:Option<usize>)
    requires g.authenticated(&a,pin),cipher@==g.entry().cipher,peer_of(*old(peer),g.entry()),
    ensures final(peer).receive_used(),peer_of(*final(peer),g.entry()),
        n matches Some(k) ==> {
            &&& !old(peer).receive_used() && !old(peer).failed()
            &&& P::open_model(old(peer).receive_key(),0,Seq::empty(),g.entry().cipher)
                ==Some(final(buffer)@.take(k as int))
        },
{
    proof {peer.packet_operations(cipher@,Seq::empty());}
    peer.open_once(cipher,buffer).ok()
}
pub open spec fn plain(slots:Seq<u8>)->Seq<u8> {seq![1u8,0,0,0,0,0,0,0,0]+slots}
// The sender's checked request constructor fixes the request header, nonce
// and encryption key before its issuance can refer to the ciphertext.
pub fn seal_slots<P:noise_nk::Primitives>(client:client::Established<noise_nk::Channel<P>>,
    slots:&[u8;4480],record:&mut[u8;4489],cipher:&mut[u8;4505])
    ->(r:Option<client::Awaiting<noise_nk::Channel<P>>>)
    requires client.valid(),
    ensures r matches Some(_) ==> final(cipher)@==P::seal_model(
        client.transport().send_key(),0,Seq::empty(),plain(slots@)),
{
    let id=[0u8;8];
    match client.request(&id,&slots[..],&mut record[..],&mut cipher[..]) {
        Ok((awaiting,n))=>{
            proof {
                let b=record@;
                assert(id@ =~= seq![0u8,0,0,0,0,0,0,0]);
                assert(b =~= plain(slots@)) by {
                    assert forall|i:int| 0<=i<b.len() implies b[i]==plain(slots@)[i] by {
                        if 1<=i<9 {assert(b.subrange(1,9)[i-1]==id@[i-1]);}
                        if i>=9 {assert(b.skip(9)[i-9]==slots@[i-9]);}
                    }
                }
                assert(cipher@.take(n as int) =~= cipher@);
                client.transport().packet_operations(cipher@,b);
            }
            Some(awaiting)
        },Err(_)=>None,
    }
}
pub proof fn local_slots<P:noise_nk::Primitives>(t:Transcript,key:Seq<u8>,slots:Seq<u8>,opened:Seq<u8>)
    requires slots.len()==4480,
        t.cipher==P::seal_model(key,0,Seq::empty(),plain(slots)),
        P::open_model(key,0,Seq::empty(),t.cipher)==Some(opened),
        P::open_model(key,0,Seq::empty(),P::seal_model(key,0,Seq::empty(),plain(slots)))==Some(plain(slots)),
    ensures opened.len()==4489 && opened.skip(9)==slots,
{
    assert(plain(slots).skip(9) =~= slots);
}

// A public receipt can be checked again only for the same challenge/fixture,
// unless two distinct inputs at one of the two SHA-256 calls collide.
pub struct Qualification {pub challenge:[u8;32],pub selector:u8}
pub open spec fn fixture_input(q:Qualification)->Seq<u8> {
    b"fv-zdr/recipient-slots/public-fixture/v1\0"@ + seq![q.selector]
}
pub open spec fn completion_input<A:Authority>(q:Qualification)->Seq<u8> {
    b"fv-zdr/recipient-slots/accepted/v1\0"@ + q.challenge@ + A::sha256(fixture_input(q))@
}
pub proof fn receipt_binding<A:Authority>(expected:Qualification,issued:Qualification)
    requires A::sha256(completion_input::<A>(expected))==A::sha256(completion_input::<A>(issued)),
    ensures
        expected==issued ||
        (completion_input::<A>(expected)!=completion_input::<A>(issued) &&
            A::sha256(completion_input::<A>(expected))==A::sha256(completion_input::<A>(issued))) ||
        (fixture_input(expected)!=fixture_input(issued) &&
            A::sha256(fixture_input(expected))==A::sha256(fixture_input(issued))),
{
    if completion_input::<A>(expected)==completion_input::<A>(issued) {
        let start=b"fv-zdr/recipient-slots/accepted/v1\0"@.len() as int;
        assert(completion_input::<A>(expected).subrange(start,start+32) =~= expected.challenge@);
        assert(completion_input::<A>(issued).subrange(start,start+32) =~= issued.challenge@);
        assert(completion_input::<A>(expected).skip(start+32) =~= A::sha256(fixture_input(expected))@);
        assert(completion_input::<A>(issued).skip(start+32) =~= A::sha256(fixture_input(issued))@);
        assert(expected.challenge =~= issued.challenge);
        assert(A::sha256(fixture_input(expected)) =~= A::sha256(fixture_input(issued)));
        assert(fixture_input(expected).last()==expected.selector);
        assert(fixture_input(issued).last()==issued.selector);
    }
}

// Version two binds the service challenge and the exact attested offer that
// the origin consumed, in addition to the public fixture and verifier nonce.
pub struct QualificationV2 {
    pub fixture:Qualification,pub service_challenge:[u8;32],pub service_offer:Seq<u8>,
}
pub open spec fn service_input(q:QualificationV2)->Seq<u8> {
    b"fv-zdr/recipient-slots/service-offer/v1\0"@ + q.service_challenge@
        + offer::word_bytes(q.service_offer.len() as u32) + q.service_offer
}
pub open spec fn completion_v2<A:Authority>(q:QualificationV2)->Seq<u8> {
    b"fv-zdr/recipient-slots/accepted/v2\0"@ + q.fixture.challenge@
        + A::sha256(fixture_input(q.fixture))@ + A::sha256(service_input(q))@
}
pub open spec fn collision<A:Authority>(a:Seq<u8>,b:Seq<u8>)->bool {
    a!=b && A::sha256(a)==A::sha256(b)
}
proof fn completion_fields<A:Authority>(q:QualificationV2)
    ensures ({
        let k=b"fv-zdr/recipient-slots/accepted/v2\0"@.len() as int;
        let b=completion_v2::<A>(q);
        &&& b.subrange(k,k+32)==q.fixture.challenge@
        &&& b.subrange(k+32,k+64)==A::sha256(fixture_input(q.fixture))@
        &&& b.skip(k+64)==A::sha256(service_input(q))@
        &&& fixture_input(q.fixture).last()==q.fixture.selector
    }),
{
    let k=b"fv-zdr/recipient-slots/accepted/v2\0"@.len() as int;
    let b=completion_v2::<A>(q);
    assert(b.subrange(k,k+32) =~= q.fixture.challenge@);
    assert(b.subrange(k+32,k+64) =~= A::sha256(fixture_input(q.fixture))@);
    assert(b.skip(k+64) =~= A::sha256(service_input(q))@);
}
proof fn service_fields(q:QualificationV2)
    ensures ({
        let k=b"fv-zdr/recipient-slots/service-offer/v1\0"@.len() as int;
        let b=service_input(q);
        &&& b.subrange(k,k+32)==q.service_challenge@
        &&& b.subrange(k+32,k+36)==offer::word_bytes(q.service_offer.len() as u32)
        &&& b.skip(k+36)==q.service_offer
    }),
{
    let k=b"fv-zdr/recipient-slots/service-offer/v1\0"@.len() as int;
    let b=service_input(q);
    assert(b.subrange(k,k+32) =~= q.service_challenge@);
    assert(b.subrange(k+32,k+36) =~= offer::word_bytes(q.service_offer.len() as u32));
    assert(b.skip(k+36) =~= q.service_offer);
}
pub proof fn service_receipt_binding<A:Authority>(a:QualificationV2,b:QualificationV2)
    requires A::sha256(completion_v2::<A>(a))==A::sha256(completion_v2::<A>(b)),
    ensures a==b || collision::<A>(completion_v2::<A>(a),completion_v2::<A>(b))
                 || collision::<A>(fixture_input(a.fixture),fixture_input(b.fixture))
                 || collision::<A>(service_input(a),service_input(b)),
{
    completion_fields::<A>(a);completion_fields::<A>(b);
    service_fields(a);service_fields(b);
    if completion_v2::<A>(a)==completion_v2::<A>(b) {
        assert(a.fixture.challenge =~= b.fixture.challenge);
        assert(A::sha256(fixture_input(a.fixture)) =~= A::sha256(fixture_input(b.fixture)));
        assert(A::sha256(service_input(a)) =~= A::sha256(service_input(b)));
        if service_input(a)==service_input(b) {
            assert(a.service_challenge =~= b.service_challenge);
        }
    }
}

pub fn signed_completion<A:Authority>(a:&A,pin:&[u8;32],now:u64,doc:&[u8],encoded:&[u8],
    Ghost(q):Ghost<QualificationV2>)->(out:Option<att::Accepted>)
    requires encoded@==completion_v2::<A>(q),
    ensures out matches Some(s) ==> att::authenticated(a,A::trust_root(),doc@,now,&s)
        && s.measurement()==*pin && s.report_data()==A::sha256(completion_v2::<A>(q)),
{
    let signed=match att::verify(a,a.root(),doc,now){Ok(s)=>s,Err(_)=>return None};
    let claim=signed.evidence();
    if !policy::same_bytes(claim.measurement,pin) {return None;}
    if !policy::same_bytes(claim.binding,&a.hash256(encoded)) {return None;}
    proof {
        assert(signed.measurement() =~= *pin);
        assert(signed.report_data() =~= A::sha256(completion_v2::<A>(q)));
    }
    Some(signed)
}
}
