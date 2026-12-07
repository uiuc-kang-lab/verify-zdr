// The challenger owns enrollment. One reduction consumes ordinary public history
// and an opaque packet port on either side of the challenge.
pub mod unconditioned_runtime {
use super::*;
use packet_environment::{PacketOracle,PacketPort};
use packet_reduction::{Builder,Reduction,Seed};
use trial_sampling::Horizon;
use causal_coin_tree::Tape;
verus! {
pub type Atom<V,G>=(Seq<V>,Seed<G>);
pub trait Gate<V,F>:Builder<Seq<V>,F,Local=[V]>{
    spec fn handoff(h:Seq<V>)->bool;
    spec fn stopped(h:Seq<V>)->bool;
    proof fn public_input(local:&[V]) ensures Self::seed(local)==local@;
    fn open(local:&[V])->(yes:bool) ensures yes==Self::handoff(local@);
    fn final_prefix(local:&[V])->(out:bool) ensures out==Self::stopped(local@);
}
// A trusted setup bridge packages the joint result. Its fields cannot be
// inspected by the machine supplied to 'run'. A real cryptographic challenger
// must implement this boundary and its true joint law using the selected process.
pub struct Issued<V,P:PacketPort>{history:Vec<V>,port:P,words:Vec<u64>}
impl<V,P:PacketPort> Issued<V,P>{
    pub closed spec fn atom(&self)->Atom<V,P::State>{(self.history@,Seed{inner:self.port.state(),words:self.words@})}
    pub closed spec fn prior(&self)->Seq<query_driver::Call>{self.port.invocations().map(|_:int,w:packet_environment::Wire|w.call)}
    pub fn provision(history:Vec<V>,port:P,words:Vec<u64>)->(s:Self)
        ensures s.atom()==(history@,Seed{inner:port.state(),words:words@}),s.prior()==port.invocations().map(|_:int,w:packet_environment::Wire|w.call),
    {Self{history,port,words}}
}
pub trait Issue<V,P:PacketPort>{
    type Entropy;
    spec fn projection(x:Self::Entropy)->Atom<V,P::State>;
    spec fn earlier(x:Self::Entropy)->Seq<query_driver::Call>;
    fn issue(x:&Self::Entropy)->(out:Issued<V,P>) ensures out.atom()==Self::projection(*x),out.prior()==Self::earlier(*x);
}
pub open spec fn decision<V,F,M,U,A,B,G>(cfg:Reduction<Seq<V>,M,U,A,B,F>,game:PacketOracle<G,u64>,
    handoff:spec_fn(Seq<V>)->bool,stopped:spec_fn(Seq<V>)->bool,h:Horizon,z:Atom<V,G>,raw:Tape)->bool {
    if handoff(z.0){cfg.run_once(game,z.0,z.1,h,raw)}else{stopped(z.0)}
}
pub fn run<V,F,R:Gate<V,F>,P:PacketPort>(start:Issued<V,P>,e:usize,c:usize,rounds:usize,width:usize,bits:&[bool],flip:bool)->(out:bool)
    requires R::config().e==e,R::config().c==c,bits.len()==rounds as nat*width as nat,
        R::handoff(start.atom().0) ==> start.atom().1.words.len()>=rounds,
    ensures out==(flip!=decision(R::config(),P::game(),|h|R::handoff(h),|h|R::stopped(h),
        Horizon{rounds:rounds as nat,bits_per_round:width as nat},start.atom(),bits@)),
{
    let Issued{history,port,words}=start;let local=history.as_slice();proof{R::public_input(local);}
    if R::open(local){
        packet_reduction::from_fair_bits::<Seq<V>,F,R,P>(local,port,words,e,c,rounds,width,bits,flip).0
    }else{flip!=R::final_prefix(local)}
}
pub fn execute<V,F,R:Gate<V,F>,P:PacketPort,I:Issue<V,P>>(
    entropy:&I::Entropy,e:usize,c:usize,rounds:usize,width:usize,bits:&[bool],flip:bool)->(out:bool)
    requires R::config().e==e,R::config().c==c,bits.len()==rounds as nat*width as nat,
        R::handoff(I::projection(*entropy).0) ==> I::projection(*entropy).1.words.len()>=rounds,
    ensures out==(flip!=decision(R::config(),P::game(),|h|R::handoff(h),|h|R::stopped(h),
        Horizon{rounds:rounds as nat,bits_per_round:width as nat},I::projection(*entropy),bits@)),
{
    let start=I::issue(entropy);run::<V,F,R,P>(start,e,c,rounds,width,bits,flip)
}
} }
