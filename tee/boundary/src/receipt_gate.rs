//! Ideal client receipt output, public write leakage and monitored epoch ownership.
use vstd::prelude::*;
use crate::{client, composition::Transport, effects::{self, Emission, Hash, PublicKind},
    handshake, offer, policy, preimage, server, transcript::{self, SourceReport}};

verus! {
/// A monitored epoch's challenge, responder public key, deployed fields and
/// hardware measurement. Epoch identity is its index in the monitored log.
pub struct Epoch {
    pub challenge:[u8;32], pub key:[u8;32],
    pub deployment:[[u8;32];4], pub measurement:Seq<u8>,
}
pub open spec fn binding(digest:spec_fn(Seq<u8>)->[u8;32],nonce:[u8;32],key:[u8;32],
    deployment:[[u8;32];4])->Seq<u8> {
    preimage::binding_input(&nonce,&key,&digest(preimage::deployment_input(&deployment)))
}
pub open spec fn issued(digest:spec_fn(Seq<u8>)->[u8;32],epoch:Epoch,approval:client::Approval)->bool {
    epoch.measurement==approval.claims.measurement@ && approval.claims.binding@==
        digest(binding(digest,epoch.challenge,epoch.key,epoch.deployment))@
}
pub open spec fn owner(epoch:Epoch,nonce:[u8;32],a:client::Approval)->bool {
    epoch.challenge@==nonce@ && epoch.key@==a.key@
        && (forall|j:int| 0<=j<4 ==> #[trigger] epoch.deployment@[j]@==a.deployment@[j]@)
        && epoch.measurement==a.claims.measurement@
}
pub open spec fn collision(digest:spec_fn(Seq<u8>)->[u8;32],x:Seq<u8>,y:Seq<u8>)->bool {
    x!=y && digest(x)@==digest(y)@
}
pub open spec fn good_owner(log:Seq<Epoch>,nonce:[u8;32],a:client::Approval)->bool {
    exists|i:int| 0<=i<log.len() && #[trigger] owner(log[i],nonce,a)
        && forall|j:int| 0<=j<log.len() && #[trigger] log[j].key@==a.key@ ==> j==i
}

/// Bad events name values from this execution, limiting the hash comparison
/// to the accepted tuple and a monitored issuance with matching signed fields.
pub open spec fn unissued(digest:spec_fn(Seq<u8>)->[u8;32],log:Seq<Epoch>,a:client::Approval)->bool {
    !(exists|i:int| 0<=i<log.len() && #[trigger] issued(digest,log[i],a))
}
pub open spec fn bad_binding(digest:spec_fn(Seq<u8>)->[u8;32],log:Seq<Epoch>,nonce:[u8;32],a:client::Approval)->bool {
    exists|i:int| 0<=i<log.len() && #[trigger] issued(digest,log[i],a)
        && (collision(digest,binding(digest,nonce,a.key,a.deployment),
            binding(digest,log[i].challenge,log[i].key,log[i].deployment))
        || collision(digest,preimage::deployment_input(&a.deployment),preimage::deployment_input(&log[i].deployment)))
}
pub open spec fn reused_key(log:Seq<Epoch>,nonce:[u8;32],a:client::Approval)->bool {
    exists|i:int,j:int| 0<=i<log.len() && 0<=j<log.len() && i!=j
        && #[trigger] owner(log[i],nonce,a) && #[trigger] log[j].key@==a.key@
}

pub proof fn binding_fields(n:[u8;32],k:[u8;32],d:[u8;32])
    ensures preimage::binding_input(&n,&k,&d).subrange(65,97)==n@,
        preimage::binding_input(&n,&k,&d).subrange(97,129)==k@,
        preimage::binding_input(&n,&k,&d).subrange(129,161)==d@,
{
    let b=preimage::binding_input(&n,&k,&d);
    assert(b.subrange(65,97) =~= n@); assert(b.subrange(97,129) =~= k@);
    assert(b.subrange(129,161) =~= d@);
}

pub proof fn deployment_fields(d:[[u8;32];4])
    ensures forall|i:int| 0<=i<4 ==> #[trigger] preimage::deployment_input(&d).subrange(31+i*32,63+i*32)==d@[i]@,
{
    assert forall|i:int| 0<=i<4 implies #[trigger] preimage::deployment_input(&d).subrange(31+i*32,63+i*32)==d@[i]@ by {
        assert(i==0 || i==1 || i==2 || i==3);
        assert(preimage::deployment_input(&d).subrange(31+i*32,63+i*32) =~= d@[i]@);
    }
}

pub proof fn approval_owner<P:client::Primitives>(expected:policy::Policy,encoded:Seq<u8>,nonce:[u8;32],
    a:client::Approval,log:Seq<Epoch>)
    requires client::approval_matches::<P>(expected,encoded,&nonce,a),
    ensures ({
        let digest=|b:Seq<u8>| P::digest(b);
        good_owner(log,nonce,a) || unissued(digest,log,a) || bad_binding(digest,log,nonce,a) || reused_key(log,nonce,a)
    }),
{
    let digest=|b:Seq<u8>| P::digest(b);
    if !unissued(digest,log,a) && !bad_binding(digest,log,nonce,a) {
        let i=choose|i:int| 0<=i<log.len() && #[trigger] issued(digest,log[i],a);
        let e=log[i];
        let d=digest(preimage::deployment_input(&a.deployment));
        let f=digest(preimage::deployment_input(&e.deployment));
        binding_fields(nonce,a.key,d); binding_fields(e.challenge,e.key,f);
        let b=binding(digest,nonce,a.key,a.deployment);
        let other=binding(digest,e.challenge,e.key,e.deployment);
        assert(a.claims.binding@==a.binding@);
        assert(digest(b)==a.binding);
        assert(digest(other)@==a.claims.binding@);
        assert(digest(b)@==digest(other)@);
        assert(issued(digest,log[i],a));
        if collision(digest,b,other) { assert(bad_binding(digest,log,nonce,a)); }
        assert(b==other);
        assert(d@ =~= f@);
        if collision(digest,preimage::deployment_input(&a.deployment),preimage::deployment_input(&e.deployment)) {
            assert(bad_binding(digest,log,nonce,a));
        }
        assert(preimage::deployment_input(&a.deployment)==preimage::deployment_input(&e.deployment));
        deployment_fields(a.deployment); deployment_fields(e.deployment);
        assert forall|j:int| 0<=j<4 implies a.deployment@[j]@==e.deployment@[j]@ by {
            assert(preimage::deployment_input(&a.deployment).subrange(31+j*32,63+j*32)==a.deployment@[j]@);
        }
        assert(owner(e,nonce,a));
        if !reused_key(log,nonce,a) {
            assert forall|j:int| 0<=j<log.len() && #[trigger] log[j].key@==a.key@ implies j==i by {
                if j!=i { assert(reused_key(log,nonce,a)); }
            }
            assert(good_owner(log,nonce,a));
        }
    }
}

/// The issuance side uses the concrete checked server start/offer relation.
/// Hardware supplies the epoch measurement and completeness of the issue log.
pub proof fn server_event<S:server::Primitives>(started:server::Started<S::Handshake>,nonce:[u8;32],
    deployment:[[u8;32];4],request:u32,response:u32,encoded:Seq<u8>)
    requires server::bound::<S>(started,&nonce,&deployment,request,response),started.encoded(encoded),
    ensures S::issued(encoded.subrange(176,encoded.len() as int),S::digest(binding(|b:Seq<u8>| S::digest(b),
        nonce,started.session().key,deployment))),
        started.session().key@==encoded.subrange(4,36),
{
    server::offered_binding::<S>(started,&nonce,&deployment,request,response,encoded);
}

pub struct Leakage {pub request:bool,pub receipt:bool,pub written:nat}
pub open spec fn leakage<T:Transport>(r:SourceReport<T>)->Leakage {
    Leakage {request:r.events.len()>=1,receipt:r.events.len()==2,written:r.public().accepted}
}
pub open spec fn request_prefix(leak:Leakage,sent:Seq<u8>)->Seq<u8> {
    let frame=effects::frame(sent);
    if !leak.request {Seq::empty()} else if leak.written>=frame.len() {frame}
    else {frame.take(leak.written as int)}
}
pub open spec fn receipt_count(leak:Leakage,sent:Seq<u8>)->nat {
    let first=effects::frame(sent).len();
    if !leak.request || !leak.receipt || leak.written<=first {0}
    else if leak.written>=first+36 {36} else {(leak.written-first) as nat}
}
pub open spec fn receipt_prefix<D:Hash>(received:Seq<u8>,n:nat)->Seq<u8> {
    if n<=4 {offer::word_bytes(32).take(n as int)}
    else if n>=36 {offer::word_bytes(32)+D::digest(received)@}
    else {offer::word_bytes(32)+D::digest(received)@.take(n as int-4)}
}
pub open spec fn simulate<D:Hash>(leak:Leakage,sent:Seq<u8>,received:Seq<u8>)->Seq<u8> {
    request_prefix(leak,sent)+receipt_prefix::<D>(received,receipt_count(leak,sent))
}
pub open spec fn needs_digest(leak:Leakage,sent:Seq<u8>)->bool {
    receipt_count(leak,sent)>4
}
pub proof fn hidden_receipt_input<D:Hash>(leak:Leakage,sent:Seq<u8>,left:Seq<u8>,right:Seq<u8>)
    requires !needs_digest(leak,sent),
    ensures simulate::<D>(leak,sent,left)==simulate::<D>(leak,sent,right),
{}

pub open spec fn request_report<T:Transport,D:Hash>(r:SourceReport<T>)->bool {
    &&& r.valid::<D>() && r.events.len()<=2
    &&& r.events.len()>0 ==> r.events[0] is Encrypted
    &&& r.events.len()==2 ==> r.events[1] is Public && r.events[1]->Public_kind==PublicKind::Receipt
        && r.events[1].bytes()==D::digest(r.received)@
        && r.public().accepted>=effects::frame(r.events[0].bytes()).len()
}
pub open spec fn sent<T:Transport>(r:SourceReport<T>)->Seq<u8> {
    if r.events.len()>0 {r.events[0].bytes()} else {Seq::empty()}
}

/// Reconstruct the observed bytes using only public ciphertext and the fixed
/// attempted phases and byte count. Once reached, the receipt is 0..36 bytes.
pub proof fn reconstruct<T:Transport,D:Hash>(r:SourceReport<T>)
    requires request_report::<T,D>(r),
    ensures r.writes()==simulate::<D>(leakage(r),sent(r),r.received),
        leakage(r).receipt ==> effects::frame(sent(r)).len()<=leakage(r).written<=effects::frame(sent(r)).len()+36,
{
    reveal_with_fuel(effects::framed,3);
    transcript::report_bytes::<T,D>(r);
    let ev=r.events;
    let n=r.public().accepted;
    let req=effects::frame(sent(r));
    let joined=effects::framed(ev);
    let cut=choose|cut:int| 0<=cut<=joined.len() && r.after==r.before+joined.take(cut);
    assert(cut==n);
    assert(r.writes() =~= joined.take(cut));
    if ev.len()==0 {
        assert(ev =~= Seq::empty());
    } else if ev.len()==1 {
        assert(ev.drop_last() =~= Seq::empty());
        assert(ev.last()==ev[0]); assert(joined =~= req);
    } else {
        assert(ev.drop_last().drop_last() =~= Seq::empty());
        assert(ev.drop_last().last()==ev[0]); assert(ev.last()==ev[1]);
        let h=offer::word_bytes(32);
        let dg=D::digest(r.received)@;
        assert(joined =~= req+(h+dg));
        assert(joined.take(cut) =~= req+(h+dg).take(cut-req.len()));
        if cut==req.len()+36 {assert(dg.take(32) =~= dg);}
        if cut-req.len()<=4 {assert((h+dg).take(cut-req.len()) =~= h.take(cut-req.len()));}
        else {assert((h+dg).take(cut-req.len()) =~= h+dg.take(cut-req.len()-4));}
    }
}

/// Real entry points retain the exact read offer, normalized receiver identity,
/// authenticated response, owner-or-bad-event conclusion, and rendered prefix.
pub fn audit<I:effects::Io,P:client::Primitives,D:Hash>(io:&mut I,p:&mut P,expected:policy::Policy,
    nonce:&[u8;32],offer:&mut[u8],id:&[u8;8],body:&[u8],record:&mut[u8],out:&mut[u8],
    incoming:&mut[u8],plain:&mut[u8],Ghost(log):Ghost<Seq<Epoch>>)
    ->(result:Ghost<transcript::ClientRun<effects::ClientTransport<P>>>)
    ensures match result@.request {
        None=>result@.approved is None,
        Some(r)=>({
            let c=result@.approved.unwrap();
            let a=c.approval();
            let digest=|b:Seq<u8>| P::digest(b);
            &&& r.before==result@.connect.after && r.after==final(io).observed()
            &&& result@.approved is Some && c.transport().session()==(handshake::Session {key:a.key,binding:a.binding})
            &&& exists|n:int| 176<=n<=final(offer)@.len()
                && client::approval_matches::<P>(expected,#[trigger] final(offer)@.take(n),nonce,a)
            &&& good_owner(log,*nonce,a) || unissued(digest,log,a) || bad_binding(digest,log,*nonce,a) || reused_key(log,*nonce,a)
            &&& request_report::<_,D>(r) && r.writes()==simulate::<D>(leakage(r),sent(r),r.received)
            &&& leakage(r).receipt ==> transcript::receipt_wire::<P>(
                old(io).received(),final(io).received(),final(offer)@,expected,nonce,c,r.received)
            &&& leakage(r).receipt ==> exists|n:int| 26<=n<=final(incoming)@.len()
                && r.received==#[trigger] final(incoming)@.take(n)
                && crate::records::response_valid(final(plain)@.take(n-16),id@,a.max_response as usize)
                && exists|before:effects::ClientTransport<P>| before.session()==c.transport().session()
                    && before.transcript()==c.transport().transcript()
                    && #[trigger] before.incoming(r.received)==Some(final(plain)@.take(n-16))
        }),
    },
{
    let result=transcript::checked_client_attempt::<I,P,D>(io,p,expected,nonce,offer,id,body,record,out,incoming,plain);
    proof {
        if let Some(r)=result@.request {
            let c=result@.approved.unwrap();
            c.endpoint_binding();
            let n=choose|n:int| 176<=n<=offer@.len()
                && client::approval_matches::<P>(expected,#[trigger] offer@.take(n),nonce,c.approval());
            approval_owner::<P>(expected,offer@.take(n),*nonce,c.approval(),log);
            reconstruct::<_,D>(r);
        }
    }
    result
}
/// Production specialization. The same accepted offer prefix carries fresh
/// PCR/report data and a path/signature verified at the authority's fixed root.
pub fn nitro_attempt<I:effects::Io,A:crate::nitro_client::Authority,N:crate::nitro_client::Initiator,
    D:Hash>(io:&mut I,p:&mut crate::nitro_client::Attested<A,N>,expected:policy::Policy,
    nonce:&[u8;32],offer:&mut[u8],id:&[u8;8],body:&[u8],record:&mut[u8],out:&mut[u8],
    incoming:&mut[u8],plain:&mut[u8],Ghost(log):Ghost<Seq<Epoch>>)
    ->(result:Ghost<transcript::ClientRun<effects::ClientTransport<crate::nitro_client::Attested<A,N>>>>)
    ensures match result@.request {
        None=>result@.approved is None,
        Some(r)=>({
            let c=result@.approved.unwrap();
            let a=c.approval();
            let digest=|b:Seq<u8>| N::digest(b);
            &&& r.before==result@.connect.after && r.after==final(io).observed()
            &&& result@.approved is Some && c.transport().session().key==a.key && c.transport().session().binding==a.binding
            &&& exists|n:int| 176<=n<=final(offer)@.len()
                && client::approval_matches::<crate::nitro_client::Attested<A,N>>(expected,#[trigger] final(offer)@.take(n),nonce,a)
                && crate::nitro_client::authenticated::<A>(final(offer)@.subrange(176,n),a.claims)
            &&& good_owner(log,*nonce,a) || unissued(digest,log,a) || bad_binding(digest,log,*nonce,a) || reused_key(log,*nonce,a)
            &&& request_report::<_,D>(r) && r.writes()==simulate::<D>(leakage(r),sent(r),r.received)
            &&& leakage(r).receipt ==> transcript::receipt_wire::<crate::nitro_client::Attested<A,N>>(
                old(io).received(),final(io).received(),final(offer)@,expected,nonce,c,r.received)
            &&& leakage(r).receipt ==> exists|n:int| 26<=n<=final(incoming)@.len()
                && r.received==#[trigger] final(incoming)@.take(n)
                && crate::records::response_valid(final(plain)@.take(n-16),id@,a.max_response as usize)
                && exists|before:effects::ClientTransport<crate::nitro_client::Attested<A,N>>|
                    before.session()==c.transport().session() && before.transcript()==c.transport().transcript()
                    && #[trigger] before.incoming(r.received)==Some(final(plain)@.take(n-16))
        }),
    },
{
    let result=audit::<I,crate::nitro_client::Attested<A,N>,D>(io,p,expected,nonce,offer,id,body,record,out,
        incoming,plain,Ghost(log));
    proof {
        if result@.request is Some {
            let a=result@.approved.unwrap().approval();
            let n=choose|n:int| 176<=n<=offer@.len()
                && client::approval_matches::<crate::nitro_client::Attested<A,N>>(expected,#[trigger] offer@.take(n),nonce,a);
            let enc=offer@.take(n);
            assert(enc.subrange(176,enc.len() as int) =~= offer@.subrange(176,n));
            assert(crate::nitro_client::authenticated::<A>(offer@.subrange(176,n),a.claims));
            assert((|b:Seq<u8>| N::digest(b)) =~= (|b:Seq<u8>| <crate::nitro_client::Attested<A,N> as client::Primitives>::digest(b)));
        }
    }
    result
}

/// Each paired draw may supply different ideal ciphertexts and leakage. Only an
/// actually consulted response ciphertext is required for exact reconstruction.
pub struct Draw<T:Transport> {
    pub source:SourceReport<T>,pub leak:Leakage,pub request:Seq<u8>,pub received:Seq<u8>,pub weight:nat,
}
pub open spec fn unmatched<T:Transport>(x:Draw<T>)->bool {
    let l=leakage(x.source);
    l!=x.leak || request_prefix(l,sent(x.source))!=request_prefix(l,x.request)
        || receipt_count(l,sent(x.source))!=receipt_count(l,x.request)
        || (needs_digest(l,sent(x.source)) && x.source.received!=x.received)
}
pub proof fn paired_view<T:Transport,D:Hash>(x:Draw<T>)
    requires request_report::<T,D>(x.source),!unmatched(x),
    ensures x.source.writes()==simulate::<D>(x.leak,x.request,x.received),
{
    reconstruct::<T,D>(x.source);
    if !needs_digest(x.leak,sent(x.source)) {
        hidden_receipt_input::<D>(x.leak,sent(x.source),x.source.received,x.received);
    }
}

pub open spec fn tally<T:Transport,D:Hash>(draws:Seq<Draw<T>>,test:spec_fn(Seq<u8>)->bool)
    ->(nat,nat,nat) decreases draws.len(),
{
    if draws.len()==0 {(0,0,0)} else {
        let (source_wins,ideal,bad)=tally::<T,D>(draws.drop_last(),test);
        let x=draws.last();
        (source_wins+if test(x.source.writes()) {x.weight} else {0nat},
         ideal+if test(simulate::<D>(x.leak,x.request,x.received)) {x.weight} else {0nat},
         bad+if unmatched(x) {x.weight} else {0nat})
    }
}
/// For any finite weighted coupling the unnormalized distinguishing gap is
/// bounded by the mass of mismatched leakage or required packet inputs.
pub proof fn distinguish<T:Transport,D:Hash>(draws:Seq<Draw<T>>,test:spec_fn(Seq<u8>)->bool)
    requires forall|i:int| 0<=i<draws.len() ==> request_report::<T,D>(#[trigger] draws[i].source),
    ensures ({
        let (source_wins,ideal,bad)=tally::<T,D>(draws,test);
        source_wins<=ideal+bad && ideal<=source_wins+bad
    }),
    decreases draws.len(),
{
    if draws.len()>0 {
        let x=draws.last();
        assert forall|i:int| 0<=i<draws.drop_last().len() implies request_report::<T,D>(#[trigger] draws.drop_last()[i].source) by {
            assert(draws.drop_last()[i]==draws[i]);
        }
        distinguish::<T,D>(draws.drop_last(),test);
        if !unmatched(x) {paired_view::<T,D>(x);}
    }
}

}
