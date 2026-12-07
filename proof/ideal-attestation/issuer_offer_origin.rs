/// Bind the client approval to the public key from this reached, authorized bootstrap.
pub mod issuer_offer_origin {
use super::*;
use packet_environment::PacketPort;
use public_context::{self as pc,Claim,Offered,Issuer,Status,Mode};
use confined_boundary::{attestation_document as doc,attestation_parser as cose,binding_game as game,
    binding_monitor as mon,client,nitro_client::{Authority,Initiator,Attested},policy,preimage,offer,
    receipt_attempts::ApprovalRecord,receipt_gate::{self as gate,Epoch},signed_origin as origin};

verus! {
// Log entries are returned restricted offers. A parsed signer note belongs to the exact
// original evidence, when observed. Coverage of other platform signing activity is external.
pub struct Note {pub leaf:Seq<u8>,pub payload:Seq<u8>}
pub struct Issuance {pub offered:Offered,pub measurement:Seq<u8>,pub note:Option<Note>}
impl Issuance {
    pub open spec fn epoch(self)->Epoch {
        let c=self.offered.claim;
        Epoch{challenge:c.challenge,key:c.key,deployment:c.deployment,measurement:self.measurement}
    }
    pub open spec fn recorded<I:Issuer>(self)->bool {
        let o=self.offered;
        o.valid::<I>() && match self.note {None=>true,Some(n)=>
            exists|e:cose::Envelope| #[trigger] cose::original_fields(o.bytes@.skip(176),e)
                && e.protected@==origin::protected() && e.payload@==n.payload}
    }
}
pub open spec fn epochs(h:Seq<Issuance>)->Seq<Epoch>{h.map(|_:int,p:Issuance|p.epoch())}
pub open spec fn signs(h:Seq<Issuance>)->Seq<origin::Signing> decreases h.len(){
    if h.len()==0{Seq::empty()}else{
        let s=signs(h.drop_last());
        match h.last().note {None=>s,Some(n)=>s.push(origin::Signing{leaf:n.leaf,payload:n.payload,
            input:origin::tbs(n.payload),epoch:(h.len()-1) as nat})}
    }
}
pub open spec fn archive(h:Seq<Issuance>,leaves:Set<Seq<u8>>)->mon::Archive{
    mon::Archive{leaves,signs:signs(h)}
}
pub open spec fn agreeing_hash<I:Issuer,N:Initiator>(c:Claim)->bool{
    let u=preimage::configuration_input(c.request,c.response);
    let v=preimage::deployment_input(&c.deployment);
    let w=preimage::binding_input(&c.challenge,&c.key,&I::digest(v));
    I::digest(u)==N::digest(u) && I::digest(v)==N::digest(v) && I::digest(w)==N::digest(w)
}
pub open spec fn exact(c:Claim,m:Seq<u8>,a:client::Approval)->bool{
    c.key==a.key && c.deployment==a.deployment && c.request==a.max_request && c.response==a.max_response
        && c.binding==a.binding && m==a.claims.measurement@
}
proof fn word_injective(a:u32,b:u32)
    requires offer::word_bytes(a)==offer::word_bytes(b),
    ensures a==b,
{
    assert(((a>>24) as u8)==((b>>24) as u8) && ((a>>16) as u8)==((b>>16) as u8)
        && ((a>>8) as u8)==((b>>8) as u8) && a as u8==b as u8);
    assert(a==b) by(bit_vector)
        requires ((a>>24) as u8)==((b>>24) as u8),((a>>16) as u8)==((b>>16) as u8),
             ((a>>8) as u8)==((b>>8) as u8),a as u8==b as u8;
}
proof fn fields(req:u32,rsp:u32)
    ensures ({let x=preimage::configuration_input(req,rsp); x.len()==99 &&
        x.subrange(91,95)==offer::word_bytes(req) && x.subrange(95,99)==offer::word_bytes(rsp)}),
{
    let x=preimage::configuration_input(req,rsp);
    assert(x.subrange(91,95) =~= offer::word_bytes(req));assert(x.subrange(95,99) =~= offer::word_bytes(rsp));
}
pub enum Incident{Original,Prior(int),Configuration,Origin(mon::Reason)}
pub struct ApprovalAt{pub entry:Issuance,pub before:Seq<Issuance>,pub accepted:client::Approval,pub audit:mon::Audit}
impl ApprovalAt{
    pub open spec fn log(self)->Seq<Issuance>{self.before.push(self.entry)}
    pub open spec fn record(self)->ApprovalRecord{ApprovalRecord{challenge:self.entry.offered.claim.challenge,
        approval:self.accepted,log:epochs(self.log())}}
    pub open spec fn matches(self)->bool{exact(self.entry.offered.claim,self.entry.measurement,self.accepted)}
    pub open spec fn cfg(self)->mon::Query{
        let a=self.accepted;let c=self.entry.offered.claim;
        mon::Query::Compare(preimage::configuration_input(a.max_request,a.max_response),preimage::configuration_input(c.request,c.response))
    }
    pub open spec fn valid<A:Authority,N:Initiator>(self,i:Incident)->bool{
        let r=self.record();let t=self.audit;
        match i {
            Incident::Original=>self.matches(),
            Incident::Prior(j)=>0<=j<self.before.len() && gate::owner(self.before[j].epoch(),r.challenge,r.approval),
            Incident::Configuration=>mon::wins::<A,N>(t.archive,self.cfg())
                && match self.cfg(){mon::Query::Compare(x,y)=>x.len()==99 && y.len()==99,_=>false},
            Incident::Origin(k)=>!(k is Owned) && mon::valid::<A,N>(k,r,t),
        }
    }
    pub open spec fn classify<A:Authority,N:Initiator>(self)->Incident{
        if self.matches(){Incident::Original}else{
        let r=self.record();let k=mon::select::<A,N>(r,self.audit);
        if k is Owned {
            let j=choose|j:int| 0<=j<r.log.len() && #[trigger] gate::owner(r.log[j],r.challenge,r.approval)
                && forall|i:int|0<=i<r.log.len() && #[trigger] r.log[i].key@==r.approval.key@ ==> i==j;
            if j<self.before.len(){Incident::Prior(j)}else{Incident::Configuration}
        }else{Incident::Origin(k)}}
    }
}
pub proof fn locate<I:Issuer,A:Authority,N:Initiator>(x:ApprovalAt,expected:policy::Policy,wire:Seq<u8>)
    requires x.entry.offered.valid::<I>(),agreeing_hash::<I,N>(x.entry.offered.claim),
        client::approval_matches::<Attested<A,N>>(expected,wire,&x.entry.offered.claim.challenge,x.accepted),
        mon::checked::<A,N>(x.record(),x.audit),
    ensures x.valid::<A,N>(x.classify::<A,N>()),
{
    if x.matches(){return;}
    let r=x.record();let a=x.accepted;let o=x.entry.offered;let c=o.claim;
    mon::classify::<A,N>(r,x.audit);
    if mon::select::<A,N>(r,x.audit) is Owned {
        let j=choose|j:int| 0<=j<r.log.len() && #[trigger] gate::owner(r.log[j],r.challenge,r.approval)
            && forall|i:int|0<=i<r.log.len() && #[trigger] r.log[i].key@==r.approval.key@ ==> i==j;
        assert(gate::good_owner(r.log,r.challenge,a));
        assert(gate::owner(r.log[j],r.challenge,a));
        if j<x.before.len(){assert(r.log[j]==x.before[j].epoch());return;}
        assert(j==x.before.len());assert(r.log[j]==x.entry.epoch());
        let ep=x.entry.epoch();
        assert(gate::owner(ep,r.challenge,a));
        assert(ep.key@==a.key@);assert(c.key =~= a.key);
        assert(ep.measurement==a.claims.measurement@);
        assert(ep.deployment==c.deployment);
        assert forall|i:int|0<=i<4 implies (#[trigger] ep.deployment@[i])@==a.deployment@[i]@ by{}
        assert forall|i:int|0<=i<4 implies (#[trigger] c.deployment@[i])==a.deployment@[i] by {
            assert(ep.deployment@[i]@==a.deployment@[i]@);assert(c.deployment@[i] =~= a.deployment@[i]);
        }
        assert(c.deployment =~= a.deployment);assert(c.binding==a.binding);
        let u=preimage::configuration_input(a.max_request,a.max_response);
        let v=preimage::configuration_input(c.request,c.response);
        fields(a.max_request,a.max_response);fields(c.request,c.response);
        if u==v{word_injective(a.max_request,c.request);word_injective(a.max_response,c.response);}
        assert(u!=v);assert(mon::wins::<A,N>(x.audit.archive,x.cfg()));
    }
}
pub open spec fn fresh_book(before:Seq<Issuance>,reserved:Seq<[u8;32]>)->bool {
    forall|i:int|0<=i<before.len() ==> reserved.contains(#[trigger] before[i].offered.claim.challenge)
}
pub proof fn local_fresh<A:Authority,N:Initiator>(x:ApprovalAt,reserved:Seq<[u8;32]>)
    requires x.valid::<A,N>(x.classify::<A,N>()),fresh_book(x.before,reserved),
        !reserved.contains(x.entry.offered.claim.challenge),
    ensures !(x.classify::<A,N>() is Prior),
{
    if let Incident::Prior(j)=x.classify::<A,N>(){let prior=x.before[j].offered.claim.challenge;
        assert(gate::owner(x.before[j].epoch(),x.record().challenge,x.accepted));
        assert(prior@==x.entry.offered.claim.challenge@);
        assert(prior =~= x.entry.offered.claim.challenge);
        assert(reserved.contains(prior));}
}
pub open spec fn query(x:ApprovalAt,i:Incident)->Option<mon::Query>{match i{
    Incident::Configuration=>Some(x.cfg()),Incident::Origin(mon::Reason::Game(q))=>Some(q),_=>None}}
pub proof fn game_loss<A:Authority,N:Initiator>(x:ApprovalAt,i:Incident,r:game::Replay)
    requires x.valid::<A,N>(i),query(x,i) is Some,
        game::submitted::<A,N>(x.audit.archive,r.calls,query(x,i).unwrap(),r.verify,r.hash),
    ensures game::lost(r.calls,r.verify,r.hash),
{game::transfer::<A,N>(x.audit.archive,r.calls,query(x,i).unwrap(),r.verify,r.hash);}

// Construct the audit from the successful trusted-client return and its actual signed evidence.
pub proof fn approved<I:Issuer,A:Authority,N:Initiator>(o:Offered,before:Seq<Issuance>,measurement:Seq<u8>,note:Option<Note>,
    expected:policy::Policy,encoded:Seq<u8>,a:client::Accepted<N::Handshake>,first:Seq<u8>,leaves:Set<Seq<u8>>)->(x:ApprovalAt)
    requires o.valid::<I>(),agreeing_hash::<I,N>(o.claim),
        client::accepted::<Attested<A,N>>(expected,encoded,&o.claim.challenge,a,first),
    ensures x.entry==(Issuance{offered:o,measurement,note}),x.before==before,x.accepted==a.approval(),
        x.audit.bytes==encoded.skip(176),x.audit.archive==archive(x.log(),leaves),
        mon::from_client::<A>(x.audit.bytes,x.accepted,x.audit.raw),x.valid::<A,N>(x.classify::<A,N>()),
{
    let entry=Issuance{offered:o,measurement,note};let h=before.push(entry);
    let arc=archive(h,leaves);let v=a.approval();let ev=encoded.skip(176);
    client::accepted_binding::<Attested<A,N>>(expected,encoded,&o.claim.challenge,a,first);
    origin::accepted_report::<A,N>(expected,encoded,&o.claim.challenge,a,first,leaves,arc.signs,epochs(h));
    assert(exists|auth:A,now:u64,e:cose::Envelope,p:doc::ParsedClaims,k:Seq<u8>|
        #[trigger] origin::verified::<A>(auth,now,ev,v.claims,e,p,k));
    let (auth,now,e,p,k)=choose|auth:A,now:u64,e:cose::Envelope,p:doc::ParsedClaims,k:Seq<u8>|
        #[trigger] origin::verified::<A>(auth,now,ev,v.claims,e,p,k);
    let raw=mon::Raw{leaf:k,input:origin::tbs(e.payload@),signature:e.signature@};
    assert(origin::verified::<A>(auth,now,ev,v.claims,e,p,raw.leaf) && origin::tbs(e.payload@)==raw.input && e.signature@==raw.signature);
    assert(mon::from_client::<A>(ev,v,raw));
    let x=ApprovalAt{entry,before,accepted:v,audit:mon::Audit{bytes:ev,raw,archive:arc}};
    assert(mon::checked::<A,N>(x.record(),x.audit));locate::<I,A,N>(x,expected,encoded);x
}
pub enum Check<H:confined_boundary::handshake::Crypto>{NoReady(Status),Refused(Offered),Approved(Offered,client::Accepted<H>,Ghost<ApprovalAt>)}
// The independent auditor validates only a document already returned by the restricted issuer.
pub open spec fn authenticated_note<A:Authority>(o:Offered,n:Note)->bool{
    exists|auth:A,now:u64,e:cose::Envelope,v:doc::ParsedClaims,c:client::Claims|
        #[trigger] origin::verified::<A>(auth,now,o.bytes@.skip(176),c,e,v,n.leaf) && e.payload@==n.payload
}
fn scan<I:Issuer,A:Authority,N:Initiator>(o:&Offered,a:&A)->(n:Ghost<Option<Note>>)
    requires o.valid::<I>(),
    ensures match n@ {None=>true,Some(k)=>authenticated_note::<A>(*o,k) &&
        exists|e:cose::Envelope| #[trigger] cose::original_fields(o.bytes@.skip(176),e)
            && e.protected@==origin::protected() && e.payload@==k.payload},
{
    let ev=&o.bytes[176..];let claims=match confined_boundary::nitro_client::verify_claims(a,ev){
        None=>return Ghost(None),Some(c)=>c};
    let ghost n;
    proof{
        let c=o.claim;
        let v=client::Approval{key:c.key,binding:c.binding,deployment:c.deployment,max_request:c.request,max_response:c.response,claims};
        origin::authenticated_report::<A,N>(ev@,v,Set::empty(),Seq::empty(),Seq::empty());
        assert(exists|auth:A,now:u64,e:cose::Envelope,p:doc::ParsedClaims,k:Seq<u8>|
            #[trigger] origin::verified::<A>(auth,now,ev@,claims,e,p,k));
        let (auth,now,e,p,k)=choose|auth:A,now:u64,e:cose::Envelope,p:doc::ParsedClaims,k:Seq<u8>|
            #[trigger] origin::verified::<A>(auth,now,ev@,claims,e,p,k);
        n=Note{leaf:k,payload:e.payload@};
        assert(origin::verified::<A>(auth,now,o.bytes@.skip(176),claims,e,p,n.leaf) && e.payload@==n.payload);
        assert(authenticated_note::<A>(*o,n));
        assert(cose::original_fields(o.bytes@.skip(176),e) && e.protected@==origin::protected() && e.payload@==n.payload);
    }
    Ghost(Some(n))
}
fn returned(s:&Status)->(r:Option<&Offered>)
    ensures match r{Some(o)=>s.offered()==Some(*o),None=>s.offered() is None},
{
    match s{Status::PrologueRefused(o)|Status::PrologueSilent(o)|Status::MalformedReady(o)|
        Status::PrologueFeedback(o)|Status::Ready(o)=>Some(o),_=>None}
}
pub struct Ledger{history:Ghost<Seq<Issuance>>,leaves:Ghost<Set<Seq<u8>>>,visits:Ghost<Seq<Visit>>}
impl Ledger{
    pub closed spec fn history(&self)->Seq<Issuance>{self.history@}
    pub closed spec fn leaves(&self)->Set<Seq<u8>>{self.leaves@}
    pub closed spec fn visits(&self)->Seq<Visit>{self.visits@}
    pub open spec fn trial(&self,replay:game::Replay,weight:nat)->Trial{Trial{tape:self.visits(),replay,weight}}
    pub open spec fn audited<A:Authority,N:Initiator>(&self)->bool{
        forall|i:int|0<=i<self.visits().len() ==> (#[trigger] self.visits()[i]).qualified::<A,N>()
    }
    pub fn new()->(l:Self) ensures l.history().len()==0,l.leaves()==Set::<Seq<u8>>::empty(),l.visits().len()==0,
    {Ledger{history:Ghost(Seq::empty()),leaves:Ghost(Set::empty()),visits:Ghost(Seq::empty())}}
    pub fn cover(&mut self,leaf:&[u8])
        ensures final(self).history()==old(self).history(),final(self).leaves()==old(self).leaves().insert(leaf@),final(self).visits()==old(self).visits(),
    {self.leaves=Ghost(self.leaves@.insert(leaf@));}
    fn visit<A:Authority,N:Initiator>(&mut self,Ghost(v):Ghost<Visit>)
        requires old(self).audited::<A,N>(),v.qualified::<A,N>(),
        ensures final(self).audited::<A,N>(),final(self).visits()==old(self).visits().push(v),
            final(self).history()==old(self).history(),final(self).leaves()==old(self).leaves(),
    {
        let ghost prior=self.visits();self.visits=Ghost(prior.push(v));
        assert forall|i:int|0<=i<self.visits().len() implies (#[trigger] self.visits()[i]).qualified::<A,N>() by{
            if i<prior.len(){assert(self.visits()[i]==prior[i]);}else{assert(self.visits()[i]==v);}
        }
    }
    pub open spec fn sound<I:Issuer,A:Authority>(&self)->bool{
        forall|j:int|0<=j<self.history().len() ==> {let e=#[trigger] self.history()[j];
            e.recorded::<I>() && (e.note is Some ==> authenticated_note::<A>(e.offered,e.note.unwrap()))}
    }
}
pub fn check<I:Issuer,A:Authority,N:Initiator,P:packet_environment::PacketPort>(
    issuer:&mut I,book:&mut pc::Challenges,driver:&mut query_driver::Driver,queue:&mut query_driver::PublicQueue,
    port:&mut packet_reduction::Sealed<P>,journal:&mut pc::Journal<P::State>,nonce:&[u8],mode:Mode,expected:policy::Policy,
    request:u32,response:u32,received:&[u8],primitives:&mut Attested<A,N>,first:&mut [u8;48],
    ledger:&mut Ledger,auditor:&A)
    ->(r:Check<N::Handshake>)
    requires old(journal).linked(old(driver),old(queue),old(port)),old(journal).rows@.len()==0,old(journal).orders@.len()==0,
        old(port).state().words.len()>=mode.before_context()+2,forall|input:Seq<u8>| #[trigger] I::digest(input)==N::digest(input),
        old(ledger).sound::<I,A>(),old(ledger).audited::<A,N>(),
    ensures final(journal).linked(final(driver),final(queue),final(port)),final(ledger).sound::<I,A>(),final(ledger).audited::<A,N>(),
        final(ledger).visits()==old(ledger).visits().push(Visit{attempt:match r{Check::Approved(_,_,g)=>Some(g@),_=>None}}),
        forall|replay:game::Replay,w:nat| (#[trigger] final(ledger).trial(replay,w)).well::<A,N>(),
        final(ledger).leaves()==old(ledger).leaves(),
        final(ledger).history().take(old(ledger).history().len() as int)==old(ledger).history(),
        match r{Check::NoReady(s)=>final(ledger).history().len()==old(ledger).history().len()+if s.offered() is Some{1int}else{0int},
            _=>final(ledger).history().len()==old(ledger).history().len()+1},
        match r{
            Check::NoReady(s)=>!(s is Ready),
            Check::Refused(o)=>pc::sourced_from::<I>(mode,o,final(journal).rows@,nonce@,*expected.deployment,request,response)
                && final(journal).rows@[mode.before_context() as int+1].reply==Some(pc::ready_bytes(&o)),
            Check::Approved(o,a,g)=>{
                let x=g@;let rs=final(journal).rows@;
                &&& pc::sourced_from::<I>(mode,o,rs,nonce@,*expected.deployment,request,response)
                &&& rs.len()==mode.before_context()+2 && rs[mode.before_context() as int+1].reply==Some(pc::ready_bytes(&o))
                &&& I::authorized(o.claim) && I::issued(o.claim,o.bytes@.skip(176))
                &&& final(issuer).activity()==old(issuer).activity()+pc::issued_events(o.claim,Some(o.bytes@.skip(176)))
                &&& client::accepted::<Attested<A,N>>(expected,received@,&o.claim.challenge,a,final(first)@)
                &&& x.entry.offered==o && x.entry.measurement==expected.measurement@ && x.entry.recorded::<I>()
                &&& x.before==old(ledger).history() && final(ledger).history()==x.log() && x.accepted==a.approval() && x.audit.bytes==received@.skip(176)
                &&& x.audit.archive==archive(x.log(),old(ledger).leaves()) && mon::from_client::<A>(x.audit.bytes,x.accepted,x.audit.raw)
                &&& x.valid::<A,N>(x.classify::<A,N>()) && (x.classify::<A,N>() is Original)==x.matches()
                &&& final(book).seen@==old(book).seen@.push(o.claim.challenge)
                &&& (!old(book).seen@.contains(o.claim.challenge) && fresh_book(old(ledger).history(),old(book).seen@) ==> !(x.classify::<A,N>() is Prior))
            }
        },
{
    let ghost reserved=book.seen@;let ghost before=ledger.history();let ghost leaves=ledger.leaves();
    let status=pc::bootstrap_from(issuer,book,driver,queue,port,journal,nonce,*expected.deployment,request,response,mode);
    let ghost previous_visits=ledger.visits();
    let accepted=match &status{Status::Ready(o)=>client::approve(primitives,expected,&o.claim.challenge,received,first),_=>None};
    if let Some(o)=returned(&status){
        let n=scan::<I,A,N>(o,auditor);
        let ghost e=Issuance{offered:*o,measurement:expected.measurement@,note:n@};
        assert(e.recorded::<I>());
        assert(e.note is Some ==> authenticated_note::<A>(e.offered,e.note.unwrap()));
        assert forall|j:int|0<=j<before.len() implies {let h=#[trigger] before[j];h.recorded::<I>()
            && (h.note is Some ==> authenticated_note::<A>(h.offered,h.note.unwrap()))} by{assert(before[j]==ledger.history()[j]);}
        ledger.history=Ghost(before.push(e));
        proof{
            assert(ledger.history().take(before.len() as int) =~= before);
            assert forall|j:int|0<=j<ledger.history().len() implies {
                let h=#[trigger] ledger.history()[j];h.recorded::<I>() && (h.note is Some ==> authenticated_note::<A>(h.offered,h.note.unwrap()))}
                by {if j<before.len(){assert(ledger.history()[j]==before[j]);}else{assert(ledger.history()[j]==e);}}
        }
    }else{assert(before.take(before.len() as int) =~= before);}
    assert(ledger.visits()==previous_visits);
    assert(ledger.audited::<A,N>());
    let o=match status{Status::Ready(o)=>o,other=>{ledger.visit::<A,N>(Ghost(Visit{attempt:None}));return Check::NoReady(other)}};
    let a=match accepted{Some(a)=>a,None=>{ledger.visit::<A,N>(Ghost(Visit{attempt:None}));return Check::Refused(o)}};
    let ghost x;
    proof{
        x=approved::<I,A,N>(o,before,expected.measurement@,ledger.history().last().note,expected,received@,a,first@,leaves);
        if !reserved.contains(o.claim.challenge) && fresh_book(before,reserved){local_fresh::<A,N>(x,reserved);}
    }
    ledger.visit::<A,N>(Ghost(Visit{attempt:Some(x)}));
    Check::Approved(o,a,Ghost(x))
}

pub enum Kind{Clean,EarlierChallenge,Uncovered,Provisioning,ReusedKey,Game,Unlinked}
pub struct Visit{pub attempt:Option<ApprovalAt>}
impl Visit{
    pub open spec fn qualified<A:Authority,N:Initiator>(self)->bool{match self.attempt{
        None=>true,Some(x)=>x.valid::<A,N>(x.classify::<A,N>())}}

    pub open spec fn wrong(self)->bool{match self.attempt{None=>false,Some(x)=>!x.matches()}}
    pub open spec fn kind<A:Authority,N:Initiator>(self,replay:game::Replay)->Kind{
        match self.attempt{None=>Kind::Clean,Some(x)=>{
            let k=x.classify::<A,N>();
            match k{Incident::Original=>Kind::Clean,Incident::Prior(_)=>Kind::EarlierChallenge,
                Incident::Origin(mon::Reason::Uncovered)=>Kind::Uncovered,
                Incident::Origin(mon::Reason::Provisioning(_))=>Kind::Provisioning,
                Incident::Origin(mon::Reason::KeyReuse)=>Kind::ReusedKey,_=>{
                    let q=query(x,k);
                    if q is Some && game::submitted::<A,N>(x.audit.archive,replay.calls,q.unwrap(),replay.verify,replay.hash)
                    {Kind::Game}else{Kind::Unlinked}
                }}
        }}
    }
}
pub open spec fn first(tape:Seq<Visit>)->Option<int> decreases tape.len(){
    if tape.len()==0{None}else{let f=first(tape.drop_last());if f is Some{f}
        else if tape.last().wrong(){Some(tape.len()-1)}else{None}}
}
pub proof fn earliest(tape:Seq<Visit>)
    ensures match first(tape){Some(i)=>0<=i<tape.len() && tape[i].wrong()
        && forall|j:int|0<=j<i ==> !(#[trigger] tape[j]).wrong(),
        None=>forall|j:int|0<=j<tape.len() ==> !(#[trigger] tape[j]).wrong()},
    decreases tape.len(),
{if tape.len()>0{
    let prev=tape.drop_last();earliest(prev);
    assert forall|j:int|0<=j<tape.len()-1 implies (#[trigger] tape[j])==prev[j] by{}
}}
pub struct Trial{pub tape:Seq<Visit>,pub replay:game::Replay,pub weight:nat}
impl Trial{
    pub open spec fn bucket<A:Authority,N:Initiator>(self)->Kind{match first(self.tape){
        Some(i)=>self.tape[i].kind::<A,N>(self.replay),None=>Kind::Clean}}
    pub open spec fn well<A:Authority,N:Initiator>(self)->bool{forall|i:int|0<=i<self.tape.len() ==>
        (#[trigger]self.tape[i]).qualified::<A,N>()}
    pub open spec fn game(self)->bool{let r=self.replay;game::lost(r.calls,r.verify,r.hash)}
}
pub open spec fn weight(ts:Seq<Trial>,event:spec_fn(Trial)->bool)->nat decreases ts.len(){
    if ts.len()==0{0}else{weight(ts.drop_last(),event)+if event(ts.last()){ts.last().weight}else{0nat}}
}
pub open spec fn bin<A:Authority,N:Initiator>(ts:Seq<Trial>,k:Kind)->nat{
    weight(ts,|t:Trial|t.bucket::<A,N>()==k)
}
pub proof fn counted<A:Authority,N:Initiator>(ts:Seq<Trial>)
    requires forall|j:int|0<=j<ts.len() ==> (#[trigger] ts[j]).well::<A,N>(),
    ensures weight(ts,|t:Trial|exists|i:int|0<=i<t.tape.len() && (#[trigger] t.tape[i]).wrong())
        == bin::<A,N>(ts,Kind::EarlierChallenge)+bin::<A,N>(ts,Kind::Uncovered)+bin::<A,N>(ts,Kind::Provisioning)
           +bin::<A,N>(ts,Kind::ReusedKey)+bin::<A,N>(ts,Kind::Game)+bin::<A,N>(ts,Kind::Unlinked),
        bin::<A,N>(ts,Kind::Game)<=weight(ts,|t:Trial|t.game()),
    decreases ts.len(),
{
    if ts.len()==0{return;}
    let prev=ts.drop_last();
    assert forall|j:int|0<=j<prev.len() implies (#[trigger] prev[j]).well::<A,N>() by{assert(prev[j]==ts[j]);}
    counted::<A,N>(prev);
    let t=ts.last();earliest(t.tape);
    if let Some(i)=first(t.tape){
        let v=t.tape[i];let x=v.attempt.unwrap();let k=x.classify::<A,N>();
        assert(v.wrong());assert(x.valid::<A,N>(k));assert(!(k is Original));
        assert(exists|j:int|0<=j<t.tape.len() && (#[trigger] t.tape[j]).wrong());
        if v.kind::<A,N>(t.replay)==Kind::Game{game_loss::<A,N>(x,k,t.replay);assert(t.game());}
    }
    match t.bucket::<A,N>(){Kind::Clean=>{},Kind::EarlierChallenge=>{},Kind::Uncovered=>{},Kind::Provisioning=>{},
        Kind::ReusedKey=>{},Kind::Game=>{},Kind::Unlinked=>{}}
}
}
}
