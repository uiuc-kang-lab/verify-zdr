//! The production client's evidence acceptance and Noise construction share
//! this adapter. The trust root, clock and cryptographic primitives come from
//! the platform. The verified code binds the parsed claims to the client.
use alloc::vec::Vec;
use vstd::prelude::*;
use crate::{attestation_acceptance as attestation, client, handshake::{self, Crypto}};

verus! {
pub trait Authority:attestation::Primitives {
    spec fn trust_root()->Seq<u8>;
    fn root(&self)->(root:&[u8]) ensures root@==Self::trust_root();
    fn now(&self)->Option<u64>;
}

pub open spec fn maps(out:&attestation::Accepted,c:client::Claims)->bool {
    &&& c.platform@==b"aws-nitro-enclaves-v1"@ && c.measurement@==out.measurement()@
    &&& !c.debug && !c.application_enclave && c.tcb is AwsManaged && c.binding@==out.report_data()@
}
pub open spec fn authenticated<A:Authority>(bytes:Seq<u8>,claims:client::Claims)->bool {
    exists|a:A,now:u64,out:attestation::Accepted|
        #[trigger] attestation::authenticated(&a,A::trust_root(),bytes,now,&out) && maps(&out,claims)
}
fn copy(bytes:&[u8])->(out:Vec<u8>)
    ensures out@==bytes@,
{
    let mut out=Vec::with_capacity(bytes.len());
    let mut i=0usize;
    while i<bytes.len()
        invariant i<=bytes.len(),out@==bytes@.take(i as int),
        decreases bytes.len()-i,
    {
        out.push(bytes[i]);
        proof {assert(out@ =~= bytes@.take(i as int+1));}
        i+=1;
    }
    out
}

pub fn verify_claims_at<A:attestation::Primitives>(a:&A,root:&[u8],bytes:&[u8],now:u64)
    ->(result:Option<client::Claims>)
    ensures match result {Some(c)=>exists|out:attestation::Accepted|
        #[trigger] attestation::authenticated(a,root@,bytes@,now,&out) && maps(&out,c),None=>true},
{
    let out=match attestation::verify(a,root,bytes,now) {Ok(out)=>out,Err(_)=>return None};
    let view=out.evidence();
    let claims=client::Claims {platform:copy(view.platform),measurement:copy(view.measurement),
        debug:view.debug,application_enclave:view.application_enclave,tcb:view.tcb,binding:*view.binding};
    proof {
        assert(claims.platform@==b"aws-nitro-enclaves-v1"@);
        assert(claims.measurement@==out.measurement()@);
        assert(!claims.debug && !claims.application_enclave && claims.tcb is AwsManaged);
        assert(claims.binding@ =~= out.report_data()@);
        assert(maps(&out,claims));
    }
    Some(claims)
}

pub fn verify_claims<A:Authority>(a:&A,bytes:&[u8])->(result:Option<client::Claims>)
    ensures match result {Some(c)=>authenticated::<A>(bytes@,c),None=>true},
{
    let now=match a.now() {Some(x)=>x,None=>return None};
    let result=verify_claims_at(a,a.root(),bytes,now);
    proof {
        if result is Some {
            let c=result->Some_0;
            let out=choose|out:attestation::Accepted|
                #[trigger] attestation::authenticated(a,A::trust_root(),bytes@,now,&out) && maps(&out,c);
            assert(authenticated::<A>(bytes@,c));
        }
    }
    result
}

pub trait Initiator {
    type Handshake:Crypto;
    spec fn digest(input:Seq<u8>)->[u8;32];
    fn sha256(input:&[u8])->(out:[u8;32]) ensures out==Self::digest(input@);
    fn build_initiator(&mut self,key:&[u8;32],binding:&[u8;32])->(out:Option<Self::Handshake>)
        ensures match out {Some(s)=>s.session()==(handshake::Session {key:*key,binding:*binding})
            && s.endpoint()==handshake::Endpoint::Client && s.stage()==0 && s.transcript()==Seq::<Seq<u8>>::empty(),
            None=>true};
}

pub struct Attested<A:Authority,N:Initiator> {pub authority:A,pub noise:N}
impl<A:Authority,N:Initiator> client::Primitives for Attested<A,N> {
    type Handshake=N::Handshake;
    open spec fn authenticated(bytes:Seq<u8>,c:client::Claims)->bool {authenticated::<A>(bytes,c)}
    open spec fn digest(input:Seq<u8>)->[u8;32] {N::digest(input)}
    fn verify_evidence(&mut self,bytes:&[u8])->Option<client::Claims> {
        verify_claims(&self.authority,bytes)
    }
    fn sha256(input:&[u8])->[u8;32] {N::sha256(input)}
    fn build_initiator(&mut self,key:&[u8;32],binding:&[u8;32])->Option<Self::Handshake> {
        self.noise.build_initiator(key,binding)
    }
}
}
