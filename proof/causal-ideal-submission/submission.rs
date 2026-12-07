// Staged inside ideal_private_completion; constructors and invariant brands
// are private to the trusted ideal coordinator.
use confined_boundary::effects::measured_prelude::dummy_epoch as peer;
verus! {
pub struct PublicRequestAllocation {pub address:(usize,usize),pub record_bytes:usize}

impl<'a,C:nk::Primitives,D:Hash> Wire<'a,C,D> {
    // This receives only a public event. A recorder must establish its
    // chronological, addressed attribution to the actual record allocation.
    pub fn from_public_allocation(&self,event:PublicRequestAllocation)->(l:Option<Length<'a>>)
        requires self.channel().valid(),
        ensures
            l.is_some() <==> event.address==self.address() && 17<=event.record_bytes<=61449
                && event.record_bytes<=self.channel().approval().max_request+9,
            l matches Some(token) ==> token.address()==self.address() && token.value()+9==event.record_bytes,
    {
        let (limit,_)=self.ready.application_limits();
        if event.address.0!=self.address.0 || event.address.1!=self.address.1 || event.record_bytes<17
            || event.record_bytes>61449 || event.record_bytes-9>limit as usize {return None;}
        Some(Length{address:self.address,length:event.record_bytes-9,brand:PhantomData})
    }
}

pub struct Deferred<'a,'q,K:Selection,C:nk::Primitives>{
    owner:Owner<'a,K>, id:[u8;8], body:&'q [u8], peer:peer::Ready<C>,
}
pub struct Received<'a,'q,K:Selection,C:nk::Primitives>{
    owner:Owner<'a,K>, id:[u8;8], body:&'q [u8], open:peer::AuthenticatedRequest<C>,
}
impl<'a,K:Selection> Owner<'a,K>{
    pub fn defer<'q,C:nk::Primitives>(self,id:[u8;8],body:&'q [u8],registered:peer::Ready<C>)
        ->(r:Deferred<'a,'q,K,C>)
        ensures r.owner()==self && r.id()==id@ && r.body()==body@ && r.peer()==registered,
    {Deferred{owner:self,id,body,peer:registered}}
}
impl<'a,'q,K:Selection,C:nk::Primitives> Deferred<'a,'q,K,C>{
    pub closed spec fn owner(&self)->Owner<'a,K>{self.owner}
    pub closed spec fn id(&self)->Seq<u8>{self.id@}
    pub closed spec fn body(&self)->Seq<u8>{self.body@}
    pub closed spec fn peer(&self)->peer::Ready<C>{self.peer}
    // Sole constructor of Received. No model, cancellation decision, response
    // length, plaintext comparison or response write participates in this read.
    pub fn receive<I:Io>(self,io:&mut I)->(r:Result<Received<'a,'q,K,C>,Error>)
        ensures final(io).observed()==old(io).observed(),
            r matches Ok(t) ==> t.owner()==self.owner() && t.id()==self.id() && t.body()==self.body()
                && t.witness().original()==self.peer() && t.witness().valid()
                && final(io).received()==old(io).received()+effects::frame(t.witness().ciphertext()),
    {
        let open=peer::receive(self.peer,io)?;
        Ok(Received{owner:self.owner,id:self.id,body:self.body,open})
    }
}
pub struct PrivateResult<'a,L:Loader,K:Selection>{pending:Pending<'a,L,K>}
impl<'a,L:Loader,K:Selection> PrivateResult<'a,L,K>{
    pub closed spec fn pending(&self)->Pending<'a,L,K>{self.pending}
    // This return is on F's private outward interface only.
    pub fn release(self,f:Flush<'a>,s:ReplySent<'a>)->(out:Option<Answer>)
        requires self.pending().valid(),
        ensures out==if self.pending().answer().address==f.address() && self.pending().answer().address==s.address()
            && self.pending().length()==f.length() && self.pending().answer().record@.len()==s.bytes(){
            Some(self.pending().answer())}else{None},
    {
        if s.address.0!=self.pending.value.address.0 || s.address.1!=self.pending.value.address.1
            || s.bytes!=self.pending.value.record.len(){return None;}
        self.pending.release(f)
    }
}
pub struct ReplySent<'a>{address:(usize,usize),bytes:usize,brand:Invariant<'a>}
impl<'a> ReplySent<'a>{
    pub closed spec fn address(&self)->(usize,usize){self.address}
    pub closed spec fn bytes(&self)->usize{self.bytes}
}
pub struct PublicResponseCopy {pub address:(usize,usize),pub record_bytes:usize}
pub struct ReplyGate<'a,C:nk::Primitives>{address:(usize,usize),request:peer::AuthenticatedRequest<C>,brand:Invariant<'a>}
impl<'a,C:nk::Primitives> ReplyGate<'a,C>{
    pub closed spec fn address(&self)->(usize,usize){self.address}
    pub closed spec fn request(&self)->peer::AuthenticatedRequest<C>{self.request}
    // Alternative when four addressed source response header octets have
    // already become public. Their own timely production is an earlier duty.
    pub fn after_header<I:Io>(self,io:&mut I,address:(usize,usize),header:&[u8;4])
        ->(r:Result<ReplySent<'a>,Error>)
        requires self.request().valid(),
        ensures final(io).received()==old(io).received(),
            r matches Ok(s) ==> s.address()==self.address() && address==self.address()
                && s.bytes()+16==confined_boundary::offer::word(header@,0)
                && final(io).observed()==old(io).observed()+peer::response(self.request().original(),(s.bytes()-10) as nat),
            address!=self.address() || confined_boundary::offer::word(header@,0)<26
                || confined_boundary::offer::word(header@,0)>61466 ==> r is Err && final(io).observed()==old(io).observed(),
    {
        let count=confined_boundary::offer::read_word(header,0);
        if count<26 || count>61466 {return Err(Error::Protocol);}
        self.emit(io,PublicResponseCopy{address,record_bytes:count as usize-16})
    }

    // The source must be an already disclosed, addressed copy of the complete
    // response record. A capacity, private model result or later wire write
    // cannot establish that premise.
    pub fn emit<I:Io>(self,io:&mut I,event:PublicResponseCopy)->(r:Result<ReplySent<'a>,Error>)
        requires self.request().valid(),
        ensures final(io).received()==old(io).received(),
            event.address!=self.address() || event.record_bytes<10 || event.record_bytes>61450
                ==> r is Err && final(io).observed()==old(io).observed(),
            r matches Ok(s) ==> s.address()==self.address() && s.bytes()==event.record_bytes
                && event.address==self.address() && 10<=event.record_bytes<=61450
                && final(io).observed()==old(io).observed()+peer::response(self.request().original(),(event.record_bytes-10) as nat),
            event.address==self.address() && 10<=event.record_bytes<=61450 ==>
                effects::extension(old(io).observed(),final(io).observed(),peer::response(self.request().original(),(event.record_bytes-10) as nat)),
    {
        if self.address.0!=event.address.0 || self.address.1!=event.address.1
            || event.record_bytes<10 || event.record_bytes>61450 {return Err(Error::Protocol);}
        self.request.reply(io,event.record_bytes-10)?;
        Ok(ReplySent{address:self.address,bytes:event.record_bytes,brand:PhantomData})
    }
}
impl<'a,'q,K:Selection,C:nk::Primitives> Received<'a,'q,K,C>{
    pub closed spec fn owner(&self)->Owner<'a,K>{self.owner}
    pub closed spec fn id(&self)->Seq<u8>{self.id@}
    pub closed spec fn body(&self)->Seq<u8>{self.body@}
    pub closed spec fn witness(&self)->peer::AuthenticatedRequest<C>{self.open}

    // Private functionality call. On success caller holds the old Pending
    // and the very same open channel; no response length is published here.
    pub fn evaluate<L:Loader,F:FnMut()->bool>(self,checkpoint:&Checkpoint<L,K>,cache:&mut[u32],
        buffers:text::Buffers<'_>,cancelled:F)->(out:Option<(PrivateResult<'a,L,K>,ReplyGate<'a,C>)>)
        requires checkpoint.valid(),self.witness().valid(),confined_inference::native_float::native_model(),
            forall|f:F| f.requires(()),
        ensures out matches Some((held,gate)) ==> {
            let p=held.pending();
            let t=gate.request();
            &&& p.valid() && t==self.witness() && gate.address()==self.owner().address()
            && p.answer().address==self.owner().address() && p.claim().source==checkpoint.bytes()
            && p.claim().request==seq![1u8]+self.id()+self.body()
            && t.length()==self.body().len() && t.ciphertext().len()==self.body().len()+25
            && p.length()==self.body().len() && p.answer().record@.subrange(1,9)==self.id()
        },
    {
        if self.open.public_length()!=self.body.len(){return None;}
        let address=self.owner.address;
        let (p,_)=self.owner.submit(checkpoint,self.id,self.body,cache,buffers,cancelled)?;
        Some((PrivateResult{pending:p},ReplyGate{address,request:self.open,brand:PhantomData}))
    }
}
}
