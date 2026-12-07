pub mod public_packet_boot {
use super::*;
use packet_reduction::{Builder,Reduction};
use packet_environment::{self as pe,PacketPort};
use packet_machine::{Demo,TestPort};
use trial_sampling::Horizon;
use causal_coin_tree::Tape;
use header_round::Visible;
verus! {

// This realization reads an earlier public event even when the final event
// is identical. The secret seed cannot be passed to start() or word().
pub open spec fn first(h:Seq<u8>)->bool {h.len()>0 && h[0]==1u8}
fn public_bit(h:&[u8])->(r:bool) ensures r==first(h@), {h.len()>0 && h[0]==1}
pub open spec fn config()->Reduction<Seq<u8>,(nat,u8),(),(),(nat,u8),u8>{
    let d=packet_machine::demo_config();
    Reduction{e:d.e,c:d.c,initial:|h:Seq<u8>|(d.initial)(first(h)),
        draw:|h:Seq<u8>,i:int,r:Tape|(d.draw)(first(h),i,r),
        observer:|h:Seq<u8>|(d.observer)(first(h)),plan:d.plan,publish:d.publish}
}
impl Builder<Seq<u8>,u8> for Demo {
    type Local=[u8];
    open spec fn seed(h:&[u8])->Seq<u8>{h@}
    open spec fn config()->Reduction<Seq<u8>,(nat,u8),(),(),(nat,u8),u8>{config()}
    fn start(h:&[u8])->(r:Self){<Demo as Builder<bool,u8>>::start(&public_bit(h))}
    fn word(h:&[u8],i:usize,p:&[bool])->(v:u64){<Demo as Builder<bool,u8>>::word(&public_bit(h),i,p)}
}
pub fn example<const DUMMY:bool>(history:&[u8],secret:u8,words:Vec<u64>,raw:&[bool],flip:bool)
    ->(out:(bool,query_driver::PublicQueue,TestPort<DUMMY>,Vec<u64>))
    requires words.len()>=raw.len(),
    ensures ({
        let cfg=config();let h=Horizon{rounds:raw.len() as nat,bits_per_round:1};
        let s=packet_reduction::Seed{inner:secret,words:words@};let game=TestPort::<DUMMY>::game();
        &&& out.0==(flip!=cfg.run_once(game,history@,s,h,raw@))
        &&& out.1.calls@==pe::emitted(cfg.answers(game,history@,s,h,raw@))
    }),
{
    packet_reduction::from_fair_bits::<Seq<u8>,u8,Demo,TestPort<DUMMY>>(history,TestPort::new(secret),words,1,1,raw.len(),1,raw,flip)
}
}
}
