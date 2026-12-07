// Use a nonempty processed context for the previously checked suffix machine.
pub mod reached_fixture {
use super::*;
use header_round::Visible;
use packet_reduction::{Builder,Reduction};
use retained_fixture::Agent;
use unconditioned_runtime::Gate;
use public_context::{self as ctx,Status};
verus!{
pub struct Public;
pub open spec fn go(h:Seq<u8>)->bool{h.len()>0 && h[0]==1}
fn open(h:&[u8])->(b:bool) ensures b==go(h@),{h.len()>0 && h[0]==1}
impl Builder<Seq<u8>,u8> for Agent {
    type Local=[u8];
    open spec fn seed(h:&[u8])->Seq<u8>{h@}
    open spec fn config()->Reduction<Seq<u8>,(nat,bool),(),(),(nat,bool),u8>{
        let d=<Agent as Builder<bool,u8>>::config();
        Reduction{initial:|h:Seq<u8>|(d.initial)(go(h)),observer:|h:Seq<u8>|(d.observer)(go(h)),
            draw:|h:Seq<u8>,i:int,t:causal_coin_tree::Tape|(d.draw)(go(h),i,t),plan:d.plan,publish:d.publish,e:d.e,c:d.c}
    }
    fn start(h:&[u8])->(r:Self){<Agent as Builder<bool,u8>>::start(&open(h))}
    fn word(h:&[u8],i:usize,b:&[bool])->(r:u64){<Agent as Builder<bool,u8>>::word(&open(h),i,b)}
}
impl Gate<u8,u8> for Agent{
    open spec fn handoff(h:Seq<u8>)->bool{go(h)}
    open spec fn stopped(h:Seq<u8>)->bool{h.len()>0 && h[0]==2}
    proof fn public_input(_h:&[u8]){}
    fn open(h:&[u8])->(b:bool){open(h)}
    fn final_prefix(h:&[u8])->(b:bool){h.len()>0 && h[0]==2}
}
impl reached_driver::Label<u8,u8,Agent> for Public{
    open spec fn label(s:&Status,c:Bytes,_:ctx::Orders,_:Seq<ctx::Published>)->Seq<u8>{
        seq![if s is Ready && c.len()>0 && c[0]>0{1u8}else if s is Denied{2u8}else{0u8}]
    }
    fn public(s:&Status,c:&[u8],_:&ctx::PublicHistory)->(h:Vec<u8>){
        let k=if matches!(s,Status::Ready(_)) && c.len()>0 && c[0]>0{1u8}else if matches!(s,Status::Denied){2u8}else{0u8};
        let out=vec![k];assert(out@ =~= seq![k]);out
    }
}
}
}
