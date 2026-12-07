pub mod packet_machine {
use super::*;
use packet_reduction::Machine;
use packet_environment::{self as pe,PacketPort,arguments::{Buffers,Data}};
use query_driver::{Action,Command,Feedback,Input};
use trial_sampling::Strategies;
use header_round::{Visible,TransferView};
verus! {

pub struct Demo{events:Vec<u8>}
pub open spec fn row(v:u8)->Round<Visible<u8>>{
    Round{signal:Seq::empty(),public:Visible{transfer:TransferView::Other(Seq::empty()),feedback:0u8},
        private:seq![PrivateReply{address:(1usize,3usize),reply:Reply::Record(seq![v])}]}
}
pub open spec fn first(v:Seq<u8>)->u8 {if v.len()>0{v[0]}else{0}}
pub open spec fn byte(reply:Option<Bytes>)->u8{match reply{Some(v)=>first(v),None=>0}}
pub open spec fn data()->Data{Data{key:[0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8],first:Seq::empty(),second:Seq::empty(),third:Seq::empty(),counter:0,original:false}}
pub open spec fn order(m:(nat,u8),coin:u64)->Command{
    if m.0==0{Command::Ask(Input::Start,0)}
    else if m.0==1{Command::Feedback(Input::Start,0,Feedback::Output)}
    else if m.0==2{Command::Epoch}
    else if m.0==3 && m.1!=(coin as u8){Command::Ask(Input::Start,0)}
    else {Command::Ask(Input::Context,0)}
}
fn buffers()->(v:Buffers) ensures v.data()==data(){
    Buffers{key:[0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8],first:Vec::new(),second:Vec::new(),third:Vec::new(),counter:0,original:false}
}
impl Demo{
    pub fn new()->(r:Self) ensures r.local()==(0nat,0u8),r.past().len()==0,
    {Self{events:Vec::new()}}
}
impl Machine for Demo{
    type M=(nat,u8);type B=(nat,u8);type P=Visible<u8>;type U=();type A=();type Token=(usize,u8);
    closed spec fn local(&self)->(nat,u8){(self.events@.len(),first(self.events@))}
    closed spec fn past(&self)->History<Visible<u8>>{self.events@.map(|_:int,v:u8|row(v))}
    open spec fn observer(&self)->Strategies<Visible<u8>,(),()>{
        Strategies{env:|h:History<Visible<u8>>|if h.len()<6{Some(((),Seq::empty()))}else{None},
            host:|_:HostHistory<Visible<u8>>,_:Bytes|(),
            test:|h:History<Visible<u8>>|h.len()>3 && h[3].private==row(33).private}
    }
    open spec fn plan()->pe::Plan<(nat,u8),(),(),u64,(nat,u8)>{
        |m:(nat,u8),_:(),_:(),coin:u64|(m,order(m,coin),data())
    }
    open spec fn publish()->pe::Publish<(nat,u8),(nat,u8),Visible<u8>>{
        |m:(nat,u8),_:Action,reply:Option<Bytes>|{let v=byte(reply);
            ((m.0+1,if m.0==0{v}else{m.1}),row(v).public,row(v).private)}
    }
    open spec fn saved(t:&(usize,u8))->(nat,u8){(t.0 as nat,t.1)}
    fn command(&self,coin:u64)->(out:Option<((usize,u8),Command,Buffers)>){
        let n=self.events.len();if n>=6{return None;}
        let v=if n>0{self.events[0]}else{0};
        let order=if n==0{Command::Ask(Input::Start,0)}
            else if n==1{Command::Feedback(Input::Start,0,Feedback::Output)}
            else if n==2{Command::Epoch}
            else if n==3 && v!=(coin as u8){Command::Ask(Input::Start,0)}
            else {Command::Ask(Input::Context,0)};
        Some(((n,v),order,buffers()))
    }
    fn receive(&mut self,t:(usize,u8),_action:Action,reply:Option<Vec<u8>>,_coin:u64){
        let v=match &reply{Some(buf)=>if buf.len()>0{buf[0]}else{0},None=>0};
        self.events.push(v);
        assert(self.past() =~= old(self).past().push(row(v)));
    }
    fn decide(&self)->(out:bool){
        if self.events.len()>3 {
            let v=self.events[3];
            proof {assert(self.past()[3]==row(v));if row(v).private==row(33).private{assert(row(v).private[0]==row(33).private[0]);assert(seq![v]==seq![33u8]);assert(seq![v][0]==v);assert(seq![33u8][0]==33u8);assert(v==33);}}
            v==33
        }else{false}
    }
}

// Two fixed test games have the same initial private state, not a secret bit
// exposed to the reducer. The first response is keyed by the next private word.
pub struct TestPort<const DUMMY:bool>{seed:u8,pub calls:Vec<Input>,pub used:Vec<u64>,log:Ghost<Seq<pe::Wire>>}
impl<const DUMMY:bool> TestPort<DUMMY>{
    pub fn new(seed:u8)->(p:Self)ensures p.invocations().len()==0,p.state()==seed,
    {Self{seed,calls:Vec::new(),used:Vec::new(),log:Ghost(Seq::empty())}}
}
impl<const DUMMY:bool> pe::PacketPort for TestPort<DUMMY>{
    type State=u8;
    closed spec fn state(&self)->u8{self.seed}
    closed spec fn invocations(&self)->Seq<pe::Wire>{self.log@}
    open spec fn game()->pe::PacketOracle<u8,u64>{
        |s:u8,w:pe::Wire,k:u64|(s,match w.call.channel {
            Input::Start=>Some(seq![s ^ (k as u8) ^ (DUMMY as u8)]),
            Input::Context=>if k==9{None}else{Some(seq![33u8])},_=>None})
    }
    fn invoke(&mut self,call:query_driver::Call,address:query_driver::Address,args:pe::arguments::Arguments,coin:u64)->(out:Option<Vec<u8>>){
        self.log=Ghost(self.log@.push(pe::Wire{call,address,body:args.value()}));self.used.push(coin);self.calls.push(call.channel);
        match call.channel { Input::Start=>Some(vec![self.seed ^ (coin as u8) ^ (DUMMY as u8)]),
            Input::Context=>if coin==9{None}else{Some(vec![33u8])},_=>None}
    }
}

pub open spec fn demo_config()->packet_reduction::Reduction<bool,(nat,u8),(),(),(nat,u8),u8>{
    packet_reduction::Reduction{e:1usize,c:1usize,initial:|_:bool|(0nat,0u8),
        draw:|local:bool,_:int,prefix:causal_coin_tree::Tape| if local && prefix.len()>0 && prefix.last(){1u64}else{0u64},
        observer:|_:bool|Strategies{env:|h:History<Visible<u8>>|if h.len()<6{Some(((),Seq::empty()))}else{None},
            host:|_:HostHistory<Visible<u8>>,_:Bytes|(),
            test:|h:History<Visible<u8>>|h.len()>3 && h[3].private==row(33).private},
        plan:Demo::plan(),publish:Demo::publish()}
}
impl packet_reduction::Builder<bool,u8> for Demo{
    type Local=bool;
    open spec fn seed(l:&bool)->bool{*l}
    open spec fn config()->packet_reduction::Reduction<bool,(nat,u8),(),(),(nat,u8),u8>{demo_config()}
    fn start(local:&bool)->(r:Self){
        let m=Demo::new();let ghost d=demo_config();
        assert(m.observer().env =~= (d.observer)(*local).env);
        assert(m.observer().host =~= (d.observer)(*local).host);
        assert(m.observer().test =~= (d.observer)(*local).test);
        m
    }
    fn word(local:&bool,_i:usize,prefix:&[bool])->(c:u64){
        if *local && prefix.len()>0 && prefix[prefix.len()-1]{1}else{0}
    }
}
pub fn example<const DUMMY:bool>(local:bool,seed:u8,words:Vec<u64>,bits:&[bool],flip:bool)
    ->(out:(bool,query_driver::PublicQueue,TestPort<DUMMY>,Vec<u64>))
    requires words.len()>=bits.len(),
    ensures ({
        let h=trial_sampling::Horizon{rounds:bits.len() as nat,bits_per_round:1};
        let d=demo_config();let s=packet_reduction::Seed{inner:seed,words:words@};
        &&& out.0==(flip!=d.run_once(TestPort::<DUMMY>::game(),local,s,h,bits@))
        &&& out.1.calls@==pe::emitted(d.answers(TestPort::<DUMMY>::game(),local,s,h,bits@))
    }),
{
    packet_reduction::from_fair_bits::<bool,u8,Demo,TestPort<DUMMY>>(&local,TestPort::<DUMMY>::new(seed),
        words,1,1,bits.len(),1,bits,flip)
}

}
}
