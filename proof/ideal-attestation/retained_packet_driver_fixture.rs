pub mod retained_fixture {
use super::*;
use packet_environment::{self as pe,PacketPort,PacketOracle,Wire,arguments::{Arguments,Buffers,Data}};
use packet_reduction::{Builder,Machine,Reduction,Sealed};
use query_driver::{Action,Address,Call,Command,Driver,Feedback,Input,PublicQueue};
use header_round::{Visible,TransferView};
use causal_coin_tree::Tape;
use trial_sampling::Strategies;
use retained_packet_driver::{calls,resume};
verus! {
pub struct Toy{bit:bool,pub log:Vec<(Call,Address,Arguments)>,pub words:Vec<u64>}
impl Toy{
    pub fn parity(&self)->(v:bool) ensures v==self.state(), {self.bit}
    pub fn new()->(r:Self) ensures r.invocations().len()==0,r.state()==false,
    {Self{bit:false,log:Vec::new(),words:Vec::new()}}
}
impl PacketPort for Toy{
    type State=bool;
    closed spec fn state(&self)->bool{self.bit}
    closed spec fn invocations(&self)->Seq<Wire>{self.log@.map(|_:int,e:(Call,Address,Arguments)|Wire{call:e.0,address:e.1,body:e.2.value()})}
    open spec fn game()->PacketOracle<bool,u64>{
        |s:bool,w:Wire,k:u64|(!s,match w.call.channel{
            Input::ResponderFlight=>if k==9{None}else{Some(seq![s as u8])},
            Input::ResponderReceive=>None,
            _=>Some(seq![42u8]),
        })
    }
    fn invoke(&mut self,c:Call,address:Address,args:Arguments,k:u64)->(out:Option<Vec<u8>>){
        let ghost prev=self.invocations();let ghost w=Wire{call:c,address,body:args.value()};
        self.log.push((c,address,args));self.words.push(k);let b=self.bit;self.bit=!b;
        assert(self.invocations() =~= prev.push(w));
        match c.channel{Input::ResponderFlight=>if k==9{None}else{Some(vec![b as u8])},
            Input::ResponderReceive=>None,_=>Some(vec![42u8])}
    }
}
pub open spec fn data()->Data{let d=packet_machine::data();Data{first:seq![42u8],second:seq![43u8],third:seq![44u8],counter:17,..d}}
fn buffers()->(out:Buffers) ensures out.data()==data(),{
    let out=Buffers{key:[0u8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],first:vec![42u8],second:vec![43u8],third:vec![44u8],counter:17,original:false};
    assert(out.first@ =~= seq![42u8]);assert(out.second@ =~= seq![43u8]);assert(out.third@ =~= seq![44u8]);
    assert(out.key@ =~= data().key@);assert(out.key==data().key);out
}
pub open spec fn order(n:nat,first:bool,k:u64)->Command{
    if n==0{Command::Ask(Input::ResponderFlight,0)}
    else if n==1{Command::Feedback(Input::ResponderFlight,0,if first{Feedback::Output}else{Feedback::Abandon})}
    else if n==2{Command::Ask(Input::ResponderReceive,0)}
    else if n==3{Command::Feedback(Input::ResponderReceive,0,Feedback::Output)}
    else if n==4 || n==5{Command::Ask(Input::ResponderSend,0)}
    else if n==6{Command::Attempt(0)}
    else if k==1{Command::Ask(Input::InitiatorFirst,0)}else{Command::Ask(Input::Prologue,0)}
}
pub open spec fn row(forward:bool,reply:bool)->Round<Visible<u8>>{
    Round{signal:Seq::empty(),public:Visible{transfer:TransferView::Other(Seq::empty()),feedback:forward as u8},
        private:if reply{seq![PrivateReply{address:(1usize,7usize),reply:Reply::Connected}]}else{Seq::empty()}}
}
pub open spec fn observer()->Strategies<Visible<u8>,(),()>{
    Strategies{env:|hist:History<Visible<u8>>|if hist.len()<8 && (hist.len()<3 || hist[0].private.len()>0){Some(((),Seq::empty()))}else{None},
        host:|_:HostHistory<Visible<u8>>,_:Bytes|(),test:|h:History<Visible<u8>>|h.len()>7 && h[7].private.len()>0}
}
pub struct Agent {seen:Vec<(bool,bool)>}
impl Machine for Agent{
    type M=(nat,bool);type B=(nat,bool);type U=();type A=();type P=Visible<u8>;type Token=(usize,bool);
    closed spec fn local(&self)->(nat,bool){(self.seen.len() as nat,self.seen.len()>0 && self.seen@[0].1)}
    closed spec fn past(&self)->History<Visible<u8>>{self.seen@.map(|_:int,v:(bool,bool)|row(v.0,v.1))}
    open spec fn observer(&self)->Strategies<Visible<u8>,(),()>{observer()}
    open spec fn plan()->pe::Plan<(nat,bool),(),(),u64,(nat,bool)>{|m:(nat,bool),_:(),_:(),k:u64|(m,order(m.0,m.1,k),data())}
    open spec fn publish()->pe::Publish<(nat,bool),(nat,bool),Visible<u8>>{
        |m:(nat,bool),a:Action,reply:Option<Bytes>|{let r=row(a is Forward,reply.is_some());
            ((m.0+1,if m.0==0{reply.is_some()}else{m.1}),r.public,r.private)}
    }
    open spec fn saved(t:&(usize,bool))->(nat,bool){(t.0 as nat,t.1)}
    fn command(&self,k:u64)->(out:Option<((usize,bool),Command,Buffers)>){
        let n=self.seen.len();let first=n>0 && self.seen[0].1;
        if n>=8 || n>=3 && !first{return None;}
        let c=if n==0{Command::Ask(Input::ResponderFlight,0)}
            else if n==1{Command::Feedback(Input::ResponderFlight,0,if first{Feedback::Output}else{Feedback::Abandon})}
            else if n==2{Command::Ask(Input::ResponderReceive,0)}
            else if n==3{Command::Feedback(Input::ResponderReceive,0,Feedback::Output)}
            else if n==4 || n==5{Command::Ask(Input::ResponderSend,0)}
            else if n==6{Command::Attempt(0)}
            else if k==1{Command::Ask(Input::InitiatorFirst,0)}else{Command::Ask(Input::Prologue,0)};
        Some(((n,first),c,buffers()))
    }
    fn receive(&mut self,_:(usize,bool),a:Action,reply:Option<Vec<u8>>,_k:u64){
        let observed=(matches!(a,Action::Forward(_)),reply.is_some());self.seen.push(observed);
        assert(self.past() =~= old(self).past().push(row(observed.0,observed.1)));
    }
    fn decide(&self)->(out:bool){self.seen.len()>7 && self.seen[7].1}
}
impl Builder<bool,u8> for Agent{
    type Local=bool;
    open spec fn seed(l:&bool)->bool{*l}
    open spec fn config()->Reduction<bool,(nat,bool),(),(),(nat,bool),u8>{
        Reduction{e:1,c:1,initial:|_:bool|(0nat,false),draw:|l:bool,_:int,b:Tape|if l && b.len()>0 && b.last(){1u64}else{0u64},
            observer:|_:bool|observer(),plan:Agent::plan(),publish:Agent::publish()}
    }
    fn start(_:&bool)->(r:Self){Agent{seen:Vec::new()}}
    fn word(l:&bool,_:usize,p:&[bool])->(k:u64){if *l && p.len()>0 && p[p.len()-1]{1}else{0}}
}
// Preserve the same sealed port through all three prelude packet invocations.
fn step(d:&mut Driver,q:&mut PublicQueue,p:&mut Sealed<Toy>,c:Command)
    requires old(d).valid(),old(d).snapshot().accounts(old(q).calls@),calls(old(p).invocations())==old(q).calls@,old(p).state().words.len()>0,
    ensures final(d).valid(),final(d).snapshot().accounts(final(q).calls@),calls(final(p).invocations())==final(q).calls@,
        final(p).state().words.len()+1>=old(p).state().words.len(),
{
    let ghost log=p.invocations();let ghost oldq=q.calls@;let ghost g=p.state();
    let(a,r)=pe::dispatch(d,q,p,c,buffers(),0);
    proof{if let Action::Forward(call)=a{
        let w=pe::wire(a,data()).unwrap();assert(calls(log.push(w)) =~= oldq.push(call));
    }}
}
pub fn example(accept:bool,scripting:bool,words:Vec<u64>,raw:&[bool],flip:bool)->(out:(bool,PublicQueue,Toy,Vec<u64>))
    requires words.len()>=7+raw.len(),
{
    let(mut d,mut q)=pe::start(1,1);let mut p=Sealed::new(Toy::new(),words);assert(calls(p.invocations()).len()==0);assert(calls(p.invocations()) =~= q.calls@);
    step(&mut d,&mut q,&mut p,Command::Ask(Input::Start,0));
    step(&mut d,&mut q,&mut p,Command::Feedback(Input::Start,0,Feedback::Output));step(&mut d,&mut q,&mut p,Command::Epoch);
    step(&mut d,&mut q,&mut p,Command::Ask(Input::Context,0));step(&mut d,&mut q,&mut p,Command::Feedback(Input::Context,0,Feedback::Output));
    step(&mut d,&mut q,&mut p,Command::Ask(Input::Prologue,0));
    step(&mut d,&mut q,&mut p,Command::Feedback(Input::Prologue,0,if accept{Feedback::Output}else{Feedback::Abandon}));
    let result=resume::<bool,u8,Agent,Toy>(&scripting,&mut d,&mut q,&mut p,raw.len(),1,raw,flip);
    let(toy,unused)=p.into_parts();(result,q,toy,unused)
}
} }
