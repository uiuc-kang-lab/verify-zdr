//! Witness the public sample using the existing packet operands and actual one-use channel.
use vstd::prelude::*;
use confined_boundary::{noise_nk::{Channel,Primitives},composition::clear};
#[cfg(verus_keep_ghost)]
use confined_boundary::{composition::Transport,packet_game};
use crate::operands::{self,Direction,stock};

verus! {
pub open spec fn sample<P:Primitives>(ch:&Channel<P>,d:Direction,cap:u32,record:Seq<u8>,
    original:Seq<u8>,real_arm:bool,use_original:bool,c:Seq<u8>)->bool {
    let alternate=stock::public_operand(d,cap);
    let chosen=if real_arm || use_original {original}else{alternate};
    &&& original.subrange(4,4+record.len() as int)==record
    &&& original.len()==alternate.len() && packet_game::zero(original)==packet_game::zero(alternate)
    &&& c.len()==original.len()+16 && c==P::seal_model(ch.send_key(),0,Seq::empty(),chosen)
}
pub fn seal<P:Primitives>(ch:&mut Channel<P>,d:Direction,cap:u32,
    record:&[u8],real_arm:bool,use_original:bool,cipher:&mut[u8])->(published:bool)
    requires stock::supported(d,cap),operands::admitted(d,cap,stock::zero_id(),record@),
        old(cipher).len()==cap+(if d==Direction::Initiator{29int}else{30int}),
    ensures published ==> exists|m:Seq<u8>| #[trigger] sample(old(ch),d,cap,record@,m,real_arm,use_original,final(cipher)@),
        !published ==> crate::operations::zero(final(cipher)@),
{
    let (mut original,mut alternate)=stock::submit(d,cap,record);
    let ghost m=original@;
    let ghost b=alternate@;
    let result=if real_arm || use_original {ch.seal_once(&original,cipher)}else{ch.seal_once(&alternate,cipher)};
    clear(&mut original);clear(&mut alternate);
    let Ok(n)=result else{clear(cipher);return false;};
    if n!=cipher.len(){clear(cipher);return false;}
    proof {
        let selected=if real_arm || use_original{m}else{b};
        assert(cipher@.take(n as int) =~= cipher@);
        old(ch).packet_operations(cipher@,selected);
        assert(sample(old(ch),d,cap,record@,m,real_arm,use_original,cipher@));
    }
    true
}
}
