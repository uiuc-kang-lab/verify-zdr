use vstd::prelude::*;
use alloc::vec::Vec;
use crate::{bridge::{self,Local,Live,Published},composition::{Handler,Transport},effects::{self,Hash,Io},
    header::{self,Bytes,Header},issued_joint as joint,noise_nk::Primitives,nitro_client::Initiator,
    private_peer::{Delivery,PrivateWait},stopped_tester,stopped_reading,stopped_cuts};

verus! {
// The client-side checkpoint is an actual output-return boundary, reached
// before the simulator API sees the publicly forwarded ciphertext body.
pub struct Dated {pub head:Header,k:usize,word:Ghost<Bytes>}
impl Dated{
    pub closed spec fn header(&self)->Header{self.head}
    pub closed spec fn k(&self)->usize{self.k}
    pub closed spec fn word(&self)->Bytes{self.word@}
    pub open spec fn valid(&self)->bool{self.k()<=4 && self.header().done()==self.k() && self.header().cursor(self.word())}
}
pub fn checkpoint<I:Io>(h:Header,out:&mut I,k:usize)->(r:Option<Dated>)
    requires h.cursor(old(out).observed()),h.done()==0,k<=4,
    ensures r matches Some(c) ==> c.valid() && c.k()==k && c.word()==final(out).observed()
        && c.header().packet()==h.packet() && c.header().owner()==h.owner() && c.header().base()==h.base() && c.header().size()==h.size(),
{
    let next=match header::emit(h,out,k){Some(a)=>a,None=>return None};
    Some(Dated{head:next,k,word:Ghost(out.observed())})
}

pub struct Success<P:Primitives,N:Initiator,H:Handler>{
    pub private:Delivery,pub audit:Ghost<Published<P,N,H>>,
}
pub enum End<P:Primitives,N:Initiator,H:Handler>{Stopped,Incomplete,Complete(Success<P,N,H>)}
pub open spec fn public_done<P:Primitives,N:Initiator,H:Handler,D:Hash>(
    d:Dated,v:Published<P,N,H>,end:Bytes)->bool{
    &&& v.base()==d.header().base() && v.owner()==d.header().owner() && v.authentic()
    &&& v.call().request.len()==d.header().size()
    &&& d.word().is_prefix_of(end)
    &&& end==(d.header().base()+effects::frame(v.call().request))+effects::frame(D::digest(v.bytes())@)
    &&& end.len()==d.header().base().len()+v.call().request.len()+40
}

// Joint honest-world harness. The public relay is called without the submitted
// cleartext or private endpoint. Only the honest role consumes that endpoint.
pub fn resume<P:Primitives,N:Initiator,H:Handler,D:Hash,I:Io,O:Io>(dated:Dated,stop:bool,
    live:Local<Live<P,N>,I,H>,wait:PrivateWait<P>,wire:Vec<u8>,out:&mut O)
    ->(r:End<P,N,H>)
    requires dated.valid(),old(out).observed()==dated.word(),wait.valid(),wire@==wait.cipher(),dated.header().packet()==wait.cipher(),
        live.state().tied(live.owner()),live.handler().ready(),
    ensures (r is Stopped)==stop, stop ==> final(out).observed()==old(out).observed(),
        r matches End::Complete(s) ==> {
            let v=s.audit@;
            &&& public_done::<P,N,H,D>(dated,v,final(out).observed())
            &&& v.call().request==wait.cipher() && v.call().before==live.handler()
            &&& v.call().live==live.state() && v.call().after.calls().len()==live.handler().calls().len()+1
            &&& joint::peers(wait,v) ==> joint::private_result(wait,v,s.private)
        },
{
    if stop{return End::Stopped;}
    let full=match header::emit(dated.head,out,4){Some(h)=>h,None=>return End::Incomplete};
    let owner=live.locator();
    let (_,publication)=match joint::relay(live,full,out,owner,wire){Some(r)=>r,None=>return End::Incomplete};
    let value=match joint::deliver::<P,N,H,D,O>(wait,&publication,out){Some(d)=>d,None=>return End::Incomplete};
    proof {
        let end=out.observed();let base=dated.header().base();let cipher=publication.call().request;
        assert(dated.word()==base+effects::frame(cipher).take(dated.k() as int)) by {
            assert(effects::frame(cipher).take(dated.k() as int) =~= dated.header().wire().take(dated.k() as int));
        }
        assert(dated.word().is_prefix_of(end)) by {
            assert forall|i:int| 0<=i<dated.word().len() implies #[trigger] end[i]==dated.word()[i] by {
                if i>=base.len(){assert(end[i]==effects::frame(cipher)[i-base.len()]);}
            }
        }
    }
    End::Complete(Success{private:value,audit:Ghost(publication)})
}

// The literal #547 test is applied externally to this participant's own
// directed word at its retained checkpoint. The bits are absent from its public API.
pub proof fn private_vote<P:Primitives,N:Initiator,H:Handler,D:Hash>(dated:Dated,v:Published<P,N,H>,
    end:Bytes,bits:u16)
    requires dated.valid(),dated.header().base().len()==88,public_done::<P,N,H,D>(dated,v,end),
        bits<8192,v.call().request.len()==256+bits,
    ensures ({
       let x=(bits>>8) as u8;let y=bits as u8;let k=dated.k() as int;
       stopped_reading::vote(x,y,k,stopped_tester::at_cut(end,Some((88+k) as usize),k))
    }),
{
    let x=(bits>>8) as u8;let y=bits as u8;let k=dated.k() as int;
    assert(x<32 && bits as int==x as int*256+y as int) by(bit_vector)
        requires bits<8192u16,x==(bits>>8) as u8,y==bits as u8;
    let ct=v.call().request;let h=stopped_cuts::header(stopped_cuts::third(x,y));
    assert(h==crate::offer::word_bytes(ct.len() as u32));
    assert forall|i:int| 0<=i<k implies #[trigger] end[88+i]==h[i] by {
        assert(end[88+i]==effects::frame(ct)[i]);
    }
    let segment=end.subrange(88,88+k);
    assert(segment =~= h.take(k));assert(segment.take(k) =~= segment);
}

pub proof fn source_origin<P:Primitives,N:Initiator,H:Handler,D:Hash>(w:PrivateWait<P>,v:Published<P,N,H>,d:Delivery,
     es:Seq<crate::packet_events::Event>,cut:int,j:int)
    requires v.authentic(),joint::peers(w,v),joint::private_result(w,v,d),
        0<=cut<=j<es.len()-1,es[j]==crate::transparent_origin::sender(v.call()),
        crate::forwarded_receipt::observed(es,crate::forwarded_receipt::Owner{
            key:v.call().live.returned().issue.offered.claim.key@,binding:v.call().live.returned().issue.offered.claim.binding@},
            v.call().live.channel().transcript()[0],v.bytes(),effects::frame(D::digest(v.bytes())@)),
        es.last().fields.er.len()==32,
        es.last().fields.er+es.last().fields.payload2_enc==v.call().live.channel().transcript()[1],
        es.last().fields.payload1.len()==0,es.last().fields.payload2.len()==0,
        es.last().fields.t1==v.call().live.channel().receive_key(),es.last().fields.t2==v.call().live.channel().send_key(),
        es.last().fields.plaintext==d.record(),
    ensures crate::forwarded_receipt::later(es,cut),es[j].fields==es.last().fields,
{
    let c=v.call();c.live.channel().packet_operations(c.response,c.record);
    crate::transparent_origin::at_stopped_receipt(c,v.owner(),es,cut,j,effects::frame(D::digest(v.bytes())@));
}
}
