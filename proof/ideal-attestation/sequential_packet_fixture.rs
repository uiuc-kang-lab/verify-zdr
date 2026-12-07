pub mod sequential_fixture {
use super::*;
use causal_coin_tree::Tape;
use multi_context::{End,Transcript};
use packet_reduction::{Builder,Reduction};
use public_context::Status;
use retained_fixture::Agent;
use unconditioned_runtime::Gate;
verus! {
pub struct Public;
pub open spec fn go(h:Seq<u16>)->bool { h.len()>0 && h[0]==1 }
fn open(h:&[u16])->(b:bool) ensures b==go(h@) { h.len()>0 && h[0]==1 }
impl Builder<Seq<u16>,u8> for Agent {
    type Local=[u16];
    open spec fn seed(h:&[u16])->Seq<u16> { h@ }
    open spec fn config()->Reduction<Seq<u16>,(nat,bool),(),(),(nat,bool),u8>{
        let d=<Agent as Builder<bool,u8>>::config();
        Reduction{initial:|h:Seq<u16>|(d.initial)(go(h)),observer:|h:Seq<u16>|(d.observer)(go(h)),
            draw:|h:Seq<u16>,i:int,t:Tape|(d.draw)(go(h),i,t),plan:d.plan,publish:d.publish,e:3,c:1}
    }
    fn start(h:&[u16])->(r:Self){<Agent as Builder<bool,u8>>::start(&open(h))}
    fn word(h:&[u16],i:usize,b:&[bool])->(r:u64){<Agent as Builder<bool,u8>>::word(&open(h),i,b)}
}
impl Gate<u16,u8> for Agent{
    open spec fn handoff(h:Seq<u16>)->bool{go(h)}
    open spec fn stopped(h:Seq<u16>)->bool{h.len()>0 && h[0]==2}
    proof fn public_input(_h:&[u16]){}
    fn open(h:&[u16])->(b:bool){open(h)}
    fn final_prefix(h:&[u16])->(b:bool){h.len()>0 && h[0]==2}
}
impl sequential_driver::Label<u16,u8,Agent> for Public {
    open spec fn label(t:sequential_driver::PublicHistory)->Seq<u16>{
        seq![if t.end is Terminal{2u16}else if t.end is Limit && t.attempts.len()>0 && t.attempts.last().result is Ready{1u16}else{0u16}]
    }
    fn public(t:&Transcript)->(h:Vec<u16>){
        let a=&t.attempts;
        proof{if a.len()>0{assert(multi_context::public(a@).last()==multi_context::projection(a@.last()));}}
        let value=if matches!(t.end,End::Terminal){2u16}
            else if matches!(t.end,End::Limit) && a.len()>0 && matches!(a[a.len()-1].status,Status::Ready(_)){1u16}
            else{0u16};
        let r=vec![value];assert(r@ =~= seq![value]);r
    }
}
}
}
