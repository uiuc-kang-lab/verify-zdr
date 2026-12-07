// The finite challenger is a toy implementation of the public packet interface.
pub mod unconditioned_fixture {
use super::*;
use packet_machine::{Demo,TestPort};
use packet_reduction::{Builder,Reduction,Seed};
use packet_environment::PacketPort;
use unconditioned_runtime::{Gate,Issued,Issue,Atom};
verus! {
pub open spec fn first(h:Seq<u8>)->bool{h.len()>0 && h[0]==1u8}
pub open spec fn last(h:Seq<u8>)->bool{h.len()>0 && h[h.len()-1]==1u8}
fn flag(h:&[u8])->(v:bool) ensures v==first(h@),{h.len()>0 && h[0]==1}
pub open spec fn config()->Reduction<Seq<u8>,(nat,u8),(),(),(nat,u8),u8>{
    let d=packet_machine::demo_config();Reduction{initial:|h:Seq<u8>|(d.initial)(first(h)),draw:|h:Seq<u8>,i:int,t:causal_coin_tree::Tape|(d.draw)(first(h),i,t),
        observer:|h:Seq<u8>|(d.observer)(first(h)),plan:d.plan,publish:d.publish,e:d.e,c:d.c}
}
impl Builder<Seq<u8>,u8> for Demo {
    type Local=[u8];
    open spec fn seed(h:&[u8])->Seq<u8>{h@}
    open spec fn config()->Reduction<Seq<u8>,(nat,u8),(),(),(nat,u8),u8>{config()}
    fn start(h:&[u8])->(r:Self){<Demo as Builder<bool,u8>>::start(&flag(h))}
    fn word(h:&[u8],i:usize,p:&[bool])->(r:u64){<Demo as Builder<bool,u8>>::word(&flag(h),i,p)}
}
impl Gate<u8,u8> for Demo {
    open spec fn handoff(h:Seq<u8>)->bool{last(h)}
    open spec fn stopped(h:Seq<u8>)->bool{false}
    proof fn public_input(h:&[u8]){}
    fn open(h:&[u8])->(r:bool){h.len()>0 && h[h.len()-1]==1}
    fn final_prefix(_h:&[u8])->(r:bool){false}
}
pub struct Setup;
pub struct Inputs{pub title:u8,pub admit:bool,pub secret:u8,pub words:Vec<u64>}
impl<const DUMMY:bool> Issue<u8,TestPort<DUMMY>> for Setup{
    type Entropy=Inputs;
    open spec fn projection(x:Inputs)->Atom<u8,u8>{(seq![x.title,if x.admit{1u8}else{0u8}],Seed{inner:x.secret,words:x.words@})}
    open spec fn earlier(_x:Inputs)->Seq<query_driver::Call>{Seq::empty()}
    fn issue(x:&Inputs)->(out:Issued<u8,TestPort<DUMMY>>){
        let mut h=Vec::new();h.push(x.title);h.push(if x.admit{1u8}else{0u8});
        assert(h@ =~= seq![x.title,if x.admit{1u8}else{0u8}]);
        let port=TestPort::<DUMMY>::new(x.secret);let mut words=Vec::new();
        for i in 0..x.words.len() invariant words@==x.words@.take(i as int), {
            words.push(x.words[i]);assert(words@ =~= x.words@.take(i as int+1));
        }
        assert(words@ =~= x.words@);let out=Issued::provision(h,port,words);
        assert(out.prior().len()==0);out
    }
}
pub fn toy<const DUMMY:bool>(title:u8,admit:bool,secret:u8,words:Vec<u64>,raw:&[bool],flip:bool)->(out:bool)
    requires admit ==> words.len()>=raw.len(),
    ensures out==(flip!= (admit && config().run_once(TestPort::<DUMMY>::game(),seq![title,if admit{1u8}else{0u8}],
        Seed{inner:secret,words:words@},trial_sampling::Horizon{rounds:raw.len() as nat,bits_per_round:1},raw@))),
{
    let x=Inputs{title,admit,secret,words};unconditioned_runtime::execute::<u8,u8,Demo,TestPort<DUMMY>,Setup>(&x,1,1,raw.len(),1,raw,flip)
}
} }
