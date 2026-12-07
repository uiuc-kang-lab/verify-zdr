use alloc::vec::Vec;
use core::marker::PhantomData;
use vstd::prelude::*;
use crate::{handshake::{self,Crypto},issuer::*,nitro_client::{Authority,Initiator},offer,preimage,same_digest,server::{self,Primitives}};

verus! {

pub open spec fn failed_call(c:Claim,before:Seq<IssueEvent>,after:Seq<IssueEvent>)->bool{
    after==before+denied_event(c) || after==before+issued_events(c,None)
        || (bad_document(after) && after==before+issued_events(c,document(after)))
}
pub open spec fn stopped(before:Seq<IssueEvent>,after:Seq<IssueEvent>)->bool{
    after==before || exists|c:Claim| #[trigger] failed_call(c,before,after)
}

#[derive(Clone,Copy)]
pub struct Request {
    pub context:usize,pub nonce:[u8;32],pub fields:[[u8;32];4],pub req:u32,pub rsp:u32,
}
pub struct Provider<S:Primitives,I:Issuer,A:Authority,N:Initiator> {
    pub crypto:S,pub issuer:I,pub authority:A,pub configuration:Request,
    pub measurement:Ghost<Seq<u8>>,pub pending:Option<handshake::Session>,
    pub returned:Ghost<Option<Return>>,pub phantom:PhantomData<N>,
}

impl<S:Primitives,I:Issuer,A:Authority,N:Initiator> Provider<S,I,A,N> {
    pub fn new(crypto:S,issuer:I,authority:A,request:Request,Ghost(measurement):Ghost<Seq<u8>>)->(p:Self)
        ensures p.configuration==request,p.measurement@==measurement,p.issuer.activity()==issuer.activity(),
            p.pending is None,p.returned@ is None,
    {
        Self{crypto,issuer,authority,configuration:request,measurement:Ghost(measurement),
            pending:None,returned:Ghost(None),phantom:PhantomData}
    }
    pub open spec fn record(&self,r:Return)->bool {
        let c=r.issue.offered.claim;let m=self.configuration;
        &&& r.observed::<I,A>() && r.issue.measurement==self.measurement@
        &&& r.after==self.issuer.activity()
        &&& c.context==m.context && c.challenge==m.nonce && c.deployment==m.fields
        &&& c.request==m.req && c.response==m.rsp
    }
    pub fn generate(&mut self)->(p:Option<(S::Private,[u8;32])>)
        ensures final(self).issuer.activity()==old(self).issuer.activity(),final(self).configuration==old(self).configuration,
            final(self).measurement==old(self).measurement,final(self).pending is None,final(self).returned@ is None,
            match p {Some((k,pubkey))=>S::keypair(k,pubkey),None=>true},
    {
        self.pending=None;self.returned=Ghost(None);self.crypto.generate()
    }
    pub fn build_responder(&mut self,private:S::Private,key:&[u8;32],binding:&[u8;32])->(out:Option<S::Handshake>)
        requires S::keypair(private,*key),
        ensures final(self).configuration==old(self).configuration, final(self).measurement==old(self).measurement,
            final(self).issuer.activity()==old(self).issuer.activity(), final(self).returned@==old(self).returned@,
            match out {Some(h)=>final(self).pending==Some(h.session()) && h.session()==(handshake::Session{key:*key,binding:*binding})
                && h.endpoint()==handshake::Endpoint::Server && h.stage()==0 && h.transcript()==Seq::<Seq<u8>>::empty(),
                None=>final(self).pending is None},
    {
        let state=self.crypto.build_responder(private,key,binding);
        self.pending=if state.is_some(){Some(handshake::Session{key:*key,binding:*binding})}else{None};
        state
    }
    pub fn evidence(&mut self,binding:&[u8;32])->(doc:Option<Vec<u8>>)
        ensures final(self).configuration==old(self).configuration,final(self).measurement==old(self).measurement,
            final(self).pending is None,
            crate::coverage::prefix(old(self).issuer.activity(),final(self).issuer.activity()),
            match final(self).returned@ {None=>doc is None && stopped(old(self).issuer.activity(),final(self).issuer.activity()),Some(r)=>
                final(self).record(r) && r.before==old(self).issuer.activity() && old(self).pending is Some
                && r.issue.offered.claim.key==old(self).pending.unwrap().key
                && match doc {None=>true,Some(d)=>d@==r.issue.offered.bytes@.skip(176)
                    && r.issue.offered.claim.binding==*binding && old(self).pending.unwrap().binding==*binding}},
    {
        let ghost before=self.issuer.activity();
        proof{assert(before.take(before.len() as int) =~= before);}
        self.returned=Ghost(None);
        let pending=match self.pending.take(){Some(s)=>s,None=>return None};
        let m=self.configuration;
        if !same_digest(&pending.binding,binding) || !offer::valid_limits(m.req,m.rsp) {return None;}
        let cfg=I::hash(&preimage::configuration(m.req,m.rsp));
        if !same_digest(&cfg,&m.fields[3]){return None;}
        proof{assert(cfg =~= m.fields[3]);assert(m.fields@[3]==I::digest(preimage::configuration_input(m.req,m.rsp)));}
        let (out,r)=issue_and_audit::<I,A,N>(&mut self.issuer,&self.authority,m.context,m.nonce,pending.key,
            m.fields,m.req,m.rsp,self.measurement);
        proof{
            if r@ is None {let c=requested::<I>(m.context,m.nonce,pending.key,m.fields,m.req,m.rsp);
                assert(failed_call(c,before,self.issuer.activity()));}
        }
        self.returned=r;
        match out {
            Formation::Offered(o)=>{
                if !same_digest(&o.claim.binding,binding) {return None;}
                proof{assert(o.claim.binding =~= *binding);assert(pending.binding =~= *binding);}
                let mut doc=Vec::new();doc.extend_from_slice(&o.bytes[176..]);
                proof{assert(doc@ =~= o.bytes@.skip(176));}
                Some(doc)
            },
            _=>None,
        }
    }
}
impl<S:Primitives,I:Issuer,A:Authority,N:Initiator> Primitives for Provider<S,I,A,N>{
    type Private=S::Private;
    type Handshake=S::Handshake;
    open spec fn keypair(k:S::Private,p:[u8;32])->bool{S::keypair(k,p)}
    open spec fn digest(x:Seq<u8>)->[u8;32]{S::digest(x)}
    open spec fn issued(doc:Seq<u8>,binding:[u8;32])->bool{
        exists|r:Return| #[trigger] r.observed::<I,A>() && r.issue.offered.bytes@.skip(176)==doc
            && r.issue.offered.claim.binding==binding
    }
    fn generate(&mut self)->(p:Option<(S::Private,[u8;32])>){self.generate()}
    fn sha256(x:&[u8])->[u8;32]{S::sha256(x)}
    fn build_responder(&mut self,k:S::Private,p:&[u8;32],b:&[u8;32])->Option<S::Handshake>{self.build_responder(k,p,b)}
    fn evidence(&mut self,binding:&[u8;32])->(d:Option<Vec<u8>>){
        let got=self.evidence(binding);
        proof{if got is Some {let v=got.unwrap();
            let r=self.returned@.unwrap();assert(r.observed::<I,A>());
            assert(Self::issued(v@,*binding));
        }}
        got
    }
}
}
