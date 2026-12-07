// This module is staged inside the production producer crate.
use super::*;
use core::marker::PhantomData;
extern crate alloc;
use alloc::{vec,vec::Vec};
use confined_boundary::{artifact_loader::{self,Primitives as Loader},client,
    composition::Handler,effects::{self,dummy_client,Hash,Io,Error},
    noise_nk as nk,policy};
#[cfg(verus_keep_ghost)] use confined_inference::decoder::bf16_weights;
#[cfg(verus_keep_ghost)] use joint_environment::{Address,PrivateReply,Reply};

verus! {
pub trait Selection {const DIGEST:[u8;32];}
type Invariant<'a>=PhantomData<&'a mut &'a ()>;
pub struct Factory<'a>{brand:Invariant<'a>}
pub struct Owner<'a,K:Selection>{address:(usize,usize),request:u32,response:u32,brand:Invariant<'a>,pin:Ghost<Option<K>>}
pub struct Wire<'a,C:nk::Primitives,D:Hash>{hash:Ghost<Option<D>>,address:(usize,usize),ready:dummy_client::Ready<C>,brand:Invariant<'a>}
pub struct Length<'a>{address:(usize,usize),length:usize,brand:Invariant<'a>}
pub struct Flush<'a>{address:(usize,usize),length:usize,brand:Invariant<'a>}
pub struct ResponseLength{body:usize}
impl ResponseLength{
    pub closed spec fn value(&self)->usize{self.body}
    pub fn bytes(self)->(n:usize) ensures n==self.value(), {self.body}
}
pub struct Answer{pub address:(usize,usize),pub record:Vec<u8>}
impl Answer{
    pub open spec fn private(&self)->PrivateReply{PrivateReply{address:self.address,reply:Reply::Record(self.record@)}}
}
impl<'a> Factory<'a>{
    pub fn start<C:nk::Primitives,P:client::Primitives<Handshake=nk::Handshake<C>>,I:Io,K:Selection,D:Hash>(
        self,address:(usize,usize),io:&mut I,provider:&mut P,policy:policy::Policy,challenge:&[u8;32])
        ->(v:Result<(Owner<'a,K>,Wire<'a,C,D>),Error>)
        ensures v matches Ok((o,w)) ==> o.address()==address && w.address()==address && w.channel().valid()
            && o.limits()==(w.channel().approval().max_request,w.channel().approval().max_response)
            && w.channel().approval().deployment@[1]==K::DIGEST,
    {
        let pin=K::DIGEST;
        if !confined_boundary::same_digest(&policy.deployment[1],&pin){return Err(Error::Protocol);}
        assert(policy.deployment@[1] =~= pin);
        let ready=dummy_client::start(io,provider,policy,challenge).result?;
        let (request,response)=ready.application_limits();
        Ok((Owner{address,request,response,brand:PhantomData,pin:Ghost(None)},
            Wire{address,ready,brand:PhantomData,hash:Ghost(None)}))
    }
}
impl<'a,K:Selection> Owner<'a,K>{
    pub closed spec fn address(&self)->Address{self.address}
    pub closed spec fn limits(&self)->(u32,u32){(self.request,self.response)}
}
impl<'a> Length<'a>{
    pub closed spec fn address(&self)->Address{self.address}
    pub closed spec fn value(&self)->usize{self.length}
}
impl<'a> Flush<'a>{
    pub closed spec fn address(&self)->Address{self.address}
    pub closed spec fn length(&self)->usize{self.length}
}
impl<'a,C:nk::Primitives,D:Hash> Wire<'a,C,D>{
    pub closed spec fn address(&self)->Address{self.address}
    pub closed spec fn channel(&self)->dummy_client::Ready<C>{self.ready}
    pub fn exchange<I:Io>(self,io:&mut I,length:Length<'a>)->(v:Result<Flush<'a>,Error>)
        requires self.channel().valid(),
        ensures v matches Ok(f) ==> f.address()==self.address() && f.length()==length.value() && length.address()==self.address()
            && final(io).flushed().len()==old(io).flushed().len()+2 && final(io).flushed().last()==final(io).observed()
            && exists|rec:Seq<u8>| rec.len()==32 && dummy_client::admitted::<C,D>(self.channel(),old(io).received(),final(io).received(),rec)
                && final(io).observed()==(old(io).observed()+effects::frame(dummy_client::ciphertext(self.channel(),length.value() as nat)))+#[trigger] effects::frame(rec),
    {
        if self.address.0!=length.address.0 || self.address.1!=length.address.1 {return Err(Error::Protocol);}
        dummy_client::exchange::<I,C,D>(self.ready,io,length.length)?;
        Ok(Flush{address:self.address,length:length.length,brand:PhantomData})
    }
}

pub struct Checkpoint<L:Loader,K:Selection>{model:artifact_loader::Authenticated<L::Buffer>,pin:Ghost<Option<K>>}
impl<L:Loader,K:Selection> Checkpoint<L,K>{
    pub closed spec fn bytes(&self)->Seq<u8>{self.model.contents()}
    pub open spec fn valid(&self)->bool{L::hash_model(self.bytes())==K::DIGEST}
}
pub fn load<L:Loader,K:Selection>(reader:&mut L,expected:usize,maximum:usize)
    ->(v:Result<Checkpoint<L,K>,artifact_loader::Error<L::Error>>)
    ensures v matches Ok(w) ==> w.valid() && final(reader).eof()
        && w.bytes()==final(reader).received().skip(old(reader).received().len() as int),
{
    let model=artifact_loader::load(reader,expected,maximum,&K::DIGEST)?;
    assert(model.contents() =~= reader.received().skip(old(reader).received().len() as int));
    Ok(Checkpoint{model,pin:Ghost(None)})
}

pub struct Claim {
    pub source:Seq<u8>,pub shape:text::Shape,pub request:Seq<u8>,
    pub generated:Seq<u8>,pub end:Completion,pub maximum:usize,
    pub invocations:Seq<(Seq<u8>,Seq<u8>,Completion)>,
}
impl Claim {
    pub open spec fn permits(&self,source:Seq<u8>,record:Seq<u8>)->bool{
        crate::permitted_response(bf16_weights(source),self.shape,self.request,self.generated,self.end,record,self.maximum)
    }
}
pub struct Pending<'a,L:Loader,K:Selection>{
    value:Answer,length:usize,origin:Ghost<Claim>,brand:Invariant<'a>,marker:Ghost<Option<(L,K)>>,
}
impl<'a,L:Loader,K:Selection> Pending<'a,L,K>{
    pub closed spec fn answer(&self)->Answer{self.value}
    pub closed spec fn claim(&self)->Claim{self.origin@}
    pub closed spec fn length(&self)->usize{self.length}
    pub open spec fn valid(&self)->bool{
        &&& self.length()+9==self.claim().request.len()
        &&& self.claim().invocations==seq![(self.claim().request.skip(9),self.claim().generated,self.claim().end)]
        &&& L::hash_model(self.claim().source)==K::DIGEST && self.claim().permits(self.claim().source,self.answer().record@)
    }
    // The functionality can release this explicit metadata to the public
    // responder. It contains no grant, ID, record bytes, status or model.
    pub fn response_length(&self)->(leak:ResponseLength)
        requires self.valid(),ensures leak.value()+10==self.answer().record@.len(),
    {ResponseLength{body:self.value.record.len()-10}}
    pub fn release(self,flushed:Flush<'a>)->(v:Option<Answer>)
        ensures v==if self.answer().address==flushed.address() && self.length()==flushed.length(){Some(self.answer())}else{None},
    {
        if self.value.address.0!=flushed.address.0 || self.value.address.1!=flushed.address.1 || self.length!=flushed.length{return None;}
        Some(self.value)
    }
}

impl<'a,K:Selection> Owner<'a,K>{
    pub fn submit<L:Loader,F:FnMut()->bool>(self,checkpoint:&Checkpoint<L,K>,id:[u8;8],body:&[u8],
        cache:&mut[u32],buffers:text::Buffers<'_>,cancelled:F)->(v:Option<(Pending<'a,L,K>,Length<'a>)>)
        requires checkpoint.valid(),confined_inference::native_float::native_model(),forall|f:F| f.requires(()),
        ensures v matches Some((p,l)) ==> p.valid() && p.answer().address==self.address()
            && l.address()==self.address() && l.value()==body.len() && p.length()==body.len()
            && p.claim().source==checkpoint.bytes() && p.claim().request==seq![1u8]+id@+body@
            && p.answer().record@.subrange(1,9)==id@ && p.claim().maximum==self.limits().1,
    {
        if body.len()<8 || body.len()>self.request as usize || body.len()>61440 || self.response>61440{return None;}
        let mut model=Producer::from_authenticated(&checkpoint.model,cache,buffers,cancelled).ok()?;
        let mut q=vec![1u8];q.extend_from_slice(&id);q.extend_from_slice(body);
        assert(q@ =~= seq![1u8]+id@+body@);
        assert(q@.subrange(9,q.len() as int) =~= body@);
        assert(q@.subrange(1,9) =~= id@);
        let max=self.response as usize;
        let mut output=vec![0u8;max];
        let ghost prior=model;
        let end=model.invoke(body,&mut output);
        assert(model.calls() =~= seq![(body@,output@,end)]);
        let ghost claim=Claim{source:checkpoint.bytes(),shape:prior.shape(),request:q@,generated:output@,end,maximum:max,
            invocations:model.calls()};
        assert(prior.allowed(body@,output@,end));
        let (code,n)=match &end {
            Completion::Complete(n) if *n<=output.len()=>(0u8,*n),
            Completion::Complete(_)|Completion::Failed=>(3,0),
            Completion::Rejected=>(1,0),Completion::Cancelled=>(2,0),
        };
        let mut record=vec![2u8];record.extend_from_slice(&id);record.push(code);record.extend_from_slice(&output[..n]);
        assert(record@.subrange(1,9) =~= id@);
        assert(record@.skip(10) =~= output@.take(n as int));
        assert(output@.take(0) =~= Seq::<u8>::empty());
        assert(claim.permits(checkpoint.bytes(),record@));
        let pending=Pending{value:Answer{address:self.address,record},length:body.len(),origin:Ghost(claim),brand:PhantomData,marker:Ghost(None)};
        Some((pending,Length{address:self.address,length:body.len(),brand:PhantomData}))
    }
}

pub open spec fn observed(result:Result<Option<Answer>,Error>)->Seq<PrivateReply>{
    match result {Ok(Some(a))=>seq![a.private()],_=>Seq::empty()}
}
pub fn complete<'a,C:nk::Primitives,I:Io,D:Hash,L:Loader,K:Selection>(
    wire:Wire<'a,C,D>,io:&mut I,length:Length<'a>,pending:Pending<'a,L,K>)->(v:Result<Option<Answer>,Error>)
    requires wire.channel().valid(),pending.valid(),
    ensures match v {
        Ok(answer)=>{
            &&& final(io).flushed().len()==old(io).flushed().len()+2 && final(io).flushed().last()==final(io).observed()
            &&& exists|rec:Seq<u8>| rec.len()==32 && dummy_client::admitted::<C,D>(wire.channel(),old(io).received(),final(io).received(),rec)
                && final(io).observed()==(old(io).observed()+effects::frame(dummy_client::ciphertext(wire.channel(),length.value() as nat)))+#[trigger] effects::frame(rec)
            &&& answer==if wire.address()==pending.answer().address && length.value()==pending.length(){Some(pending.answer())}else{None}
            &&& observed(v)==if wire.address()==pending.answer().address && length.value()==pending.length(){seq![pending.answer().private()]}else{Seq::empty()}
            &&& forall|selected:Seq<u8>| #[trigger] L::hash_model(selected)==K::DIGEST && answer.is_some() ==>
                    (pending.claim().source==selected && pending.claim().permits(selected,answer.unwrap().record@))
                    || (pending.claim().source!=selected && L::hash_model(pending.claim().source)==L::hash_model(selected))
        },
        Err(_)=>observed(v).len()==0,
    },
{
    let flushed=wire.exchange::<I>(io,length)?;
    Ok(pending.release(flushed))
}
}

// Only ordinary Rust can introduce a fresh invariant lifetime. The return type
// cannot mention that lifetime, so a callback cannot export or mix the handles.
#[cfg(not(verus_keep_ghost))]
pub fn with_scope<R>(run:impl for<'a> FnOnce(Factory<'a>)->R)->R {run(Factory{brand:PhantomData})}
