//! Public fixed-cap application traffic, after enrollment of matching retained endpoints.
use vstd::prelude::*;
use confined_boundary::{noise_nk::{Channel,Primitives},offer,effects::{self,Io,Hash}};
#[cfg(verus_keep_ghost)] use confined_boundary::{composition::Transport,packet_game as packet};
use roster::{Direction,stock};
use crate::receipt;

verus! {
pub open spec fn frame<P:Primitives>(key:Seq<u8>,d:Direction,cap:u32)->Seq<u8> {
    packet::packet_frame(P::seal_model(key,0,seq![],stock::public_operand(d,cap)))
}
// No executable key projection, record input or variable plaintext sealing interface.
fn seal<P:Primitives>(ch:&mut Channel<P>,d:Direction,cap:u32)->(out:Option<Vec<u8>>)
    requires stock::supported(d,cap),
    ensures final(ch).send_key()==old(ch).send_key(),final(ch).receive_key()==old(ch).receive_key(),
        out matches Some(v) ==> v@==frame::<P>(old(ch).send_key(),d,cap)
            && final(ch).sent()==old(ch).sent().push(stock::public_operand(d,cap)),
{
    let m=stock::dummy(d,cap);
    let mut wire=vec![0u8;m.len()+20];
    let buf=wire.as_mut_slice();
    let n=match ch.seal_once(&m,&mut buf[4..]) {Ok(n)=>n,Err(_)=>return None};
    if n!=m.len()+16{return None;}
    proof {
        let body=buf@.skip(4);
        assert(body.take(n as int) =~= body);
        old(ch).packet_operations(body,m@);
    }
    let ghost original=buf@;
    offer::write_word(buf,0,n as u32);
    proof {assert(buf@.skip(4) =~= original.skip(4));assert(buf@ =~= packet::packet_frame(original.skip(4)));}
    Some(wire)
}
pub struct Pending<P:Primitives>{ ch:Channel<P>, cap:u32 }
impl<P:Primitives> Pending<P>{
    pub closed spec fn key(&self)->Seq<u8>{self.ch.receive_key()}
    pub closed spec fn cap(&self)->u32{self.cap}
    pub fn finish<I:Io,D:Hash>(mut self,io:&mut I,response:&[u8])->(ok:bool)
        requires self.cap()<=61440,
        ensures effects::extension(old(io).observed(),final(io).observed(),effects::frame(D::digest(response@.skip(4))@)),
            ok ==> final(io).observed()==old(io).observed()+effects::frame(D::digest(response@.skip(4))@)
                && self.cap()<=61440 && response.len()==self.cap()+34
                && P::open_model(self.key(),0,seq![],response@.skip(4)).is_some(),
    {
        let mut scratch=vec![0u8;self.cap as usize+14];
        let mut dest=vec![0u8;self.cap as usize+10];
        receipt::deliver::<P,I,D>(&mut self.ch,io,&[0u8;8],self.cap,response,&mut scratch,&mut dest).is_some()
    }
}
pub fn request<P:Primitives>(mut client:Channel<P>,request_cap:u32,response_cap:u32)->(out:Option<(Vec<u8>,Pending<P>)>)
    requires stock::supported(Direction::Initiator,request_cap),stock::supported(Direction::Responder,response_cap),
    ensures out matches Some((v,p)) ==> v@==frame::<P>(client.send_key(),Direction::Initiator,request_cap)
        && p.key()==client.receive_key() && p.cap()==response_cap,
{
    let v=seal(&mut client,Direction::Initiator,request_cap)?;
    Some((v,Pending{ch:client,cap:response_cap}))
}

// This function executes inside the responder that owns its Channel. A rejected public
// request cannot obtain a response. The opened bytes are compared to the fixed dummy.
pub fn respond<P:Primitives>(mut server:Channel<P>,request_cap:u32,response_cap:u32,wire:&[u8])->(out:Option<Vec<u8>>)
    requires stock::supported(Direction::Initiator,request_cap),stock::supported(Direction::Responder,response_cap),
    ensures out matches Some(v) ==> v@==frame::<P>(server.send_key(),Direction::Responder,response_cap)
        && wire@==packet::packet_frame(wire@.skip(4))
        && P::open_model(server.receive_key(),0,seq![],wire@.skip(4))==Some(stock::public_operand(Direction::Initiator,request_cap)),
{
    let ghost enrolled=server;
    let expected=stock::dummy(Direction::Initiator,request_cap);
    if wire.len()!=expected.len()+20 || offer::read_word(wire,0) as usize!=expected.len()+16{return None;}
    let mut opened=vec![0u8;expected.len()];
    let Ok(n)=server.open_once(&wire[4..],&mut opened) else{return None;};
    if n!=expected.len(){return None;}
    for i in 0..n
        invariant n==expected.len(),opened.len()==n,forall|j:int|0<=j<i ==> opened@[j]==expected@[j],
    {if opened[i]!=expected[i]{return None;}}
    proof {
        let c=wire@.skip(4);
        assert(opened@ =~= expected@);assert(opened@.take(n as int) =~= expected@);
        enrolled.packet_operations(c,expected@);
        assert(P::open_model(enrolled.receive_key(),0,seq![],c)==Some(expected@));
        assert(offer::word(wire@.take(4),0)==c.len());
        offer::canonical_word(wire@.take(4),c.len() as u32);
        assert(wire@ =~= packet::packet_frame(c));
    }
    seal(&mut server,Direction::Responder,response_cap)
}
}
