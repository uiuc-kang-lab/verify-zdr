// Candidate methods staged inside the original client capability module.
use confined_boundary::noise_nk::{Channel as PaddedChannel, Primitives as PaddedCrypto};
#[cfg(verus_keep_ghost)]
use confined_boundary::packet_game as padded_packet;
use crate::operations::{self as padded_ops,Kind as PaddedKind};
use confined_boundary::effects::{self as padded_effects,Io as PaddedIo,Hash as PaddedHash};

verus! {
/// Constructed only after a successful send. The public API offers no transport
/// extraction, replacement ID, cap override, Clone or second open.
pub struct PaddedAwaiting<P:PaddedCrypto> {
    channel:PaddedChannel<P>, id:[u8;8], response_cap:u32,
    authorization:Ghost<Approval>, request:Ghost<Seq<u8>>,
}
impl<P:PaddedCrypto> PaddedAwaiting<P> {
    pub closed spec fn transport(&self)->PaddedChannel<P> {self.channel}
    pub closed spec fn approval(&self)->Approval {self.authorization@}
    pub closed spec fn request_id(&self)->Seq<u8> {self.id@}
    pub closed spec fn request_record(&self)->Seq<u8> {self.request@}
    pub closed spec fn valid(&self)->bool {
        let ch=self.transport();let a=self.approval();let m=self.request_record();
        &&& self.response_cap==a.max_response && 1<=a.max_response<=offer::MAX_APPLICATION
        &&& 1<=a.max_request<=offer::MAX_APPLICATION && records::request_valid(m,a.max_request as usize)
        &&& m.subrange(1,9)==self.request_id()
        &&& ch.session()==(handshake::Session{key:a.key,binding:a.binding})
        &&& ch.endpoint()==handshake::Endpoint::Client && ch.transcript().len()==2
        &&& ch.received().len()==0 && ch.sent().len()==1 && ch.send_used()
        &&& ch.sent()[0].subrange(4,4+m.len() as int)==m
    }
    pub fn deliver<I:PaddedIo,D:PaddedHash>(self,io:&mut I,wire:&[u8],scratch:&mut[u8],dest:&mut[u8])->(release:Option<(u8,usize)>)
        requires self.valid(),
        ensures final(io).received()==old(io).received(),
            padded_effects::extension(old(io).observed(),final(io).observed(),padded_effects::frame(D::digest(wire@.skip(4))@)),
            padded_ops::zero(final(scratch)@),release.is_none() ==> padded_ops::zero(final(dest)@),
            release matches Some((status,n)) ==> {
                let m=final(dest)@.take(n as int);
                let p=P::open_model(self.transport().receive_key(),0,Seq::empty(),wire@.skip(4)).unwrap();
                &&& n<=final(dest).len() && records::response_valid(m,self.request_id(),self.approval().max_response as usize)
                &&& final(io).observed()==old(io).observed()+padded_effects::frame(D::digest(wire@.skip(4))@)
                &&& status==m[9] && (status!=0 ==> n==10) && padded_ops::zero(final(dest)@.skip(n as int))
                &&& P::open_model(self.transport().receive_key(),0,Seq::empty(),wire@.skip(4))==Some(p)
                &&& p.subrange(4,4+n as int)==m
                &&& wire.len()==self.approval().max_response+34
            },
    {
        let mut ch=self.channel;
        let Some(n)=crate::receipt::deliver::<P,I,D>(&mut ch,io,&self.id,self.response_cap,wire,scratch,dest) else{return None;};
        proof {
            assert(padded_effects::frame(D::digest(wire@.skip(4))@).len()==36);
            assert(io.observed()!=old(io).observed());
        }
        Some((dest[9],n))
    }
}

impl<P:PaddedCrypto> Established<PaddedChannel<P>> {
    pub fn padded_send(self,id:&[u8;8],body:&[u8],original:&mut[u8],scratch:&mut[u8],wire:&mut[u8])
        ->(next:Option<PaddedAwaiting<P>>)
        requires self.valid(),
        ensures padded_ops::zero(final(original)@) && padded_ops::zero(final(scratch)@),
            next.is_none() ==> padded_ops::zero(final(wire)@),
            next matches Some(next) ==> {
                let m=padded_packet::request(id@,body@);
                &&& next.valid() && next.approval()==self.approval() && next.request_id()==id@ && next.request_record()==m
                &&& next.transport().session()==self.transport().session() && next.transport().transcript()==self.transport().transcript()
                &&& next.transport().endpoint()==self.transport().endpoint()
                &&& final(wire).len()==self.approval().max_request+33
                &&& final(wire)@.skip(4)==P::seal_model(self.transport().send_key(),0,Seq::empty(),next.transport().sent()[0])
            },
    {
        composition::clear(original);
        if body.len()>self.max_request as usize || original.len()!=self.max_request as usize+9 {
            composition::clear(scratch);composition::clear(wire);return None;
        }
        let n=body.len()+9;
        original[0]=1;
        original[1..9].copy_from_slice(id);
        original[9..n].copy_from_slice(body);
        let ghost record=original@.take(n as int);
        proof {assert(record =~= padded_packet::request(id@,body@));assert(record.subrange(1,9) =~= id@);}
        let mut ch=self.state;
        let ok=padded_ops::send(&mut ch,&PaddedKind::Request,self.max_request,&original[..n],scratch,wire);
        composition::clear(original);
        if !ok {return None;}
        proof {assert(ch.sent()[0]==ch.sent().last());}
        Some(PaddedAwaiting{channel:ch,id:*id,response_cap:self.max_response,authorization:self.approval,request:Ghost(record)})
    }
}
}
