use vstd::prelude::*;
use alloc::{vec,vec::Vec};
use crate::{client,composition::{self,Transport},effects::{self,Hash,Io},noise_nk::{Channel,Primitives},header::Bytes};

verus! {
pub struct SealReady{owner:usize,packet:Ghost<Bytes>}
impl SealReady {
    pub closed spec fn packet(&self)->Bytes{self.packet@}
    pub closed spec fn owner(&self)->usize{self.owner}
    pub fn locator(&self)->(n:usize) ensures n==self.owner(),{self.owner}
}
pub struct PrivateWait<P:Primitives>{
    owner:usize,endpoint:client::Awaiting<Channel<P>>,
    original:Ghost<Channel<P>>,clear:Ghost<Bytes>,cipher:Ghost<Bytes>,
}
impl<P:Primitives> PrivateWait<P>{
    pub closed spec fn owner(&self)->usize{self.owner}
    pub closed spec fn endpoint(&self)->client::Awaiting<Channel<P>>{self.endpoint}
    pub closed spec fn original(&self)->Channel<P>{self.original@}
    pub closed spec fn clear(&self)->Bytes{self.clear@}
    pub closed spec fn cipher(&self)->Bytes{self.cipher@}
    pub open spec fn valid(&self)->bool{
        self.endpoint().valid() && self.original().outgoing(self.cipher(),self.clear())
        && self.clear().subrange(1,9)==self.endpoint().request_id() && self.cipher().len()==self.clear().len()+16
    }
}
pub fn submit<P:Primitives>(session:client::Established<Channel<P>>,owner:usize,id:&[u8;8],body:&[u8])
    ->(r:Option<(PrivateWait<P>,Vec<u8>,SealReady)>)
    requires session.valid(),body.len()<=61440,
    ensures r matches Some((wait,bytes,grant)) ==> grant.owner()==owner && grant.packet()==bytes@ && wait.valid() && wait.owner()==owner && wait.original()==session.transport()
        && wait.endpoint().approval()==session.approval() && wait.endpoint().request_id()==id@
        && wait.cipher()==bytes@ && wait.clear().skip(9)==body@ && bytes.len()==25+body.len(),
{
    let ghost original=session.transport();
    let mut record=vec![0u8;body.len()+9];let mut cipher=vec![0u8;body.len()+25];
    let (a,n)=match session.request(id,body,record.as_mut_slice(),cipher.as_mut_slice()){Ok(v)=>v,Err(_)=>return None};
    assert(cipher@.take(n as int) =~= cipher@);
    assert(record@.skip(9) =~= record@.subrange(9,record.len() as int));
    let ghost sent=cipher@;
    Some((PrivateWait{owner,endpoint:a,original:Ghost(original),clear:Ghost(record@),cipher:Ghost(sent)},cipher,SealReady{owner,packet:Ghost(sent)}))
}

// Only the admitted recipient holds PrivateWait. The relay receives the public
// digest frame on its Io; the caller of this private role receives the plaintext.
pub struct Delivery {status:u8,record:Vec<u8>}
impl Delivery{
    pub closed spec fn status(&self)->u8{self.status}
    pub closed spec fn record(&self)->Bytes{self.record@}
    pub fn into_private_record(self)->(v:Vec<u8>) ensures v@==self.record(),{self.record}
}
pub fn receive<P:Primitives,D:Hash,I:Io>(wait:PrivateWait<P>,address:usize,ct:&[u8],out:&mut I)
    ->(r:Option<Delivery>)
    requires wait.valid(),
    ensures r matches Some(d) ==> wait.owner()==address && wait.endpoint().transport().incoming(ct@)==Some(d.record())
        && crate::records::response_valid(d.record(),wait.endpoint().request_id(),wait.endpoint().approval().max_response as usize)
        && d.status()==d.record()[9] && final(out).observed()==old(out).observed()+effects::frame(D::digest(ct@)@),
        address!=wait.owner() ==> r.is_none() && final(out).observed()==old(out).observed(),
{
    if address!=wait.owner {return None;}
    let (_,max)=wait.endpoint.limits();
    if ct.len()<26 || ct.len()>max as usize+26{return None;}
    let mut record=vec![0u8;ct.len()-16];
    let code=match wait.endpoint.finish(ct,record.as_mut_slice()){Ok(code)=>code,Err(_)=>return None};
    let digest=D::sha256(ct);
    if effects::write_frame(out,&digest,32).is_err(){return None;}
    Some(Delivery{status:code,record})
}
}
