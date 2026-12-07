// Exhaustive finite witness for the source and game projections in each arm.
// A setup chooses the private environment and the initial oracle state.
use packet_environment::{arguments::{Arguments, Buffers}, causal_packet_oracle::Port, dispatch, start};
use query_driver::{Action, Command, Feedback, Input};
use std::collections::{BTreeMap, BTreeSet};
use Input::*;

const ROUNDS:usize = 8;
type Tape = [bool;ROUNDS];
type Draw = (bool,u64);
type Histogram<K> = BTreeMap<K,u32>;
const SETUP:[(u8,u32);2] = [(0,1),(1,3)];

#[derive(Clone, Copy)]
enum Sampler { Real, Ideal, Driver }

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
struct Trial {
    strategy:u8,
    initial_oracle:u8,
    draws:[Draw;ROUNDS],
}
fn sample(s:Sampler, seed:u8, raw:Tape)->Trial {
    let local_mask = match s { Sampler::Real=>false, Sampler::Ideal=>seed!=0, Sampler::Driver=>seed==0 };
    let mut prefix=seed as u64;
    let draws=raw.map(|b|{
        prefix=2*prefix+u64::from(b);
        (b ^ local_mask, prefix)
    });
    Trial {strategy:seed,initial_oracle:7+2*seed,draws}
}

// This policy gets a strict prefix as a slice; the branch bit is absent.
fn policy<const DUMMY:bool>(seed:u8, prefix:&[bool])->bool {
    let state=prefix.iter().fold(seed+u8::from(DUMMY),|s,&b| s.rotate_left(1) ^ u8::from(b));
    (state&1!=0) ^ (prefix.len()%3==1)
}
fn coupled<const DUMMY:bool>(seed:u8, raw:Tape, lookahead:bool)->(Trial,Trial) {
    let mut masked=raw;
    for i in 0..ROUNDS {
        masked[i]=raw[i] ^ policy::<DUMMY>(seed,&raw[..i]);
    }
    // Deliberately invalidate only the source projection in the negative run.
    if lookahead {masked[0]=raw[0] ^ raw[0];}
    let side=if DUMMY {Sampler::Ideal} else {Sampler::Real};
    (sample(side,seed,masked),sample(Sampler::Driver,seed,raw))
}

#[derive(Clone,Debug,Eq,PartialEq,Ord,PartialOrd)]
enum Operand {
    Unit, Prologue(Vec<u8>,Vec<u8>,Vec<u8>), Peer([u8;32],Vec<u8>),
    Send(Vec<u8>,bool,u64), Receive(u64,Vec<u8>),
}
fn operand(a:&Arguments)->Operand {
    match a {
        Arguments::Unit=>Operand::Unit,
        Arguments::Prologue(p,c,o)=>Operand::Prologue(p.clone(),c.clone(),o.clone()),
        Arguments::Peer(k,p)=>Operand::Peer(*k,p.clone()),
        Arguments::Send(v,b,n)=>Operand::Send(v.clone(),*b,*n),
        Arguments::Receive(n,v)=>Operand::Receive(*n,v.clone()),
    }
}
#[derive(Clone,Debug,Eq,PartialEq,Ord,PartialOrd)]
struct Observation {
    // Each signal is an intentional public message from the test environment.
    signal:Option<usize>,
    public_action:String,
    public_reply:Option<Vec<u8>>,
    private:Vec<((usize,usize),Vec<u8>)>,
}
#[derive(Clone,Debug,Eq,PartialEq,Ord,PartialOrd)]
struct ResultTrace {
    history:Vec<Observation>,
    commands:Vec<String>,
    // Complete actual typed query/answer pairs, including silent submissions.
    calls:Vec<(String,String,Operand,Option<Vec<u8>>)>,
    test:bool,
}

fn execute<const DUMMY:bool>(trial:&Trial)->ResultTrace {
    let (mut driver,mut queue)=start(2,1);
    let mut port=Port::<DUMMY>::new(trial.initial_oracle);
    let mut history:Vec<Observation>=Vec::new();
    let mut commands=Vec::new();
    let mut calls=Vec::new();
    let mut owner=0;
    let mut chosen=0;
    let mut private_bit=false;
    let mut retry=false;
    for (i,&(local,coin)) in trial.draws.iter().enumerate() {
        // The stop decision uses the delivered private reply and earlier coins.
        if i==5 && private_bit && trial.draws[4].0 {break;}
        let signal=(i==5).then_some(usize::from(private_bit));
        let cmd=match i {
            0|1 => Command::Epoch,
            2 => {owner=usize::from(local);Command::Attempt(owner)},
            3 => Command::Ask(Start,0),
            4 => Command::Feedback(Start,0,Feedback::Output),
            5 => {chosen=signal.unwrap();Command::Ask(Context,chosen)},
            6 => {
                // Public scheduling may depend on the earlier voluntary signal.
                retry=local ^ (history[5].signal==Some(1));
                if retry {Command::Ask(Context,chosen)} else {Command::Feedback(Context,chosen,Feedback::Output)}
            },
            7 if retry => Command::Feedback(Context,chosen,Feedback::Output),
            7 => Command::Ask(Prologue,chosen),
            _=>unreachable!(),
        };
        let args=Buffers {key:[trial.strategy;32],first:vec![trial.strategy,local as u8],
            second:vec![i as u8],third:vec![coin as u8],original:true,counter:coin};
        let before=queue.calls.len();
        let (action,answer)=dispatch(&mut driver,&mut queue,&mut port,cmd,args,coin);
        assert_eq!(queue.calls.len(),port.seen.len());
        assert_eq!(queue.calls.len()-before,usize::from(matches!(action,Action::Forward(_))));
        if let Action::Forward(c)=action {
            let (recorded,addr,body)=port.seen.last().unwrap();
            assert_eq!((c,c.address()),(*recorded,*addr));
            assert_eq!(queue.calls.last(),Some(&c));
            calls.push((format!("{c:?}"),format!("{addr:?}"),operand(body),answer.clone()));
        }
        match (i,retry,action) {
            (0,_,Action::Enrolled(0)) | (1,_,Action::Enrolled(1)) | (2,_,Action::Enrolled(0))
              | (4,_,Action::Recorded) | (6,true,Action::Refused) | (6,false,Action::Recorded)
              | (7,true,Action::Recorded)=>{},
            (3,_,Action::Forward(c))=>assert_eq!(c.channel,Start),
            (5,_,Action::Forward(c))=>assert_eq!((c.channel,c.context),(Context,chosen)),
            (7,false,Action::Forward(c))=>{assert_eq!((c.channel,c.context),(Prologue,chosen));assert!(answer.is_none());},
            _=>panic!("unexpected scheduled outcome at {i}: {action:?}"),
        }
        let mut private=Vec::new();
        if i==3 {
            // The local test environment privately delivers the actual Start reply,
            // tagged with the attempt registered above. This is a test projection.
            let bytes=answer.clone().unwrap();
            private_bit=bytes[0]&1!=0;
            private.push(((0,owner),bytes));
        }
        commands.push(format!("{cmd:?}"));
        history.push(Observation{signal,public_action:format!("{action:?}"),
            public_reply:if i==3 {None} else {answer},private});
    }
    let test=history.len()==ROUNDS && private_bit && !retry;
    ResultTrace{history,commands,calls,test}
}

#[derive(Default,Eq,PartialEq)]
struct Law {
    trials:Histogram<Trial>,
    views:Histogram<Vec<Observation>>,
    complete:Histogram<(Trial,ResultTrace)>,
}
fn add<K:Ord>(hist:&mut Histogram<K>,key:K,w:u32) {*hist.entry(key).or_default()+=w;}
impl Law {
    fn observe<const DUMMY:bool>(&mut self,trial:Trial,w:u32)->ResultTrace {
        let run=execute::<DUMMY>(&trial);
        add(&mut self.trials,trial.clone(),w);
        add(&mut self.views,run.history.clone(),w);
        add(&mut self.complete,(trial,run.clone()),w);
        run
    }
}
// Build the reference sampler directly as a tree of two equal-weight choices.
// It runs only one side, without ever constructing a paired or transformed trial.
fn reference<const DUMMY:bool>(s:Sampler)->Law {
    fn visit<const DUMMY:bool>(s:Sampler,seed:u8,w:u32,tape:&mut Tape,depth:usize,out:&mut Law) {
        if depth==ROUNDS {out.observe::<DUMMY>(sample(s,seed,*tape),w);return;}
        for b in [false,true] {tape[depth]=b;visit::<DUMMY>(s,seed,w,tape,depth+1,out);}
    }
    let mut law=Law::default();
    for (seed,w) in SETUP {visit::<DUMMY>(s,seed,w,&mut [false;ROUNDS],0,&mut law);}
    law
}

fn check<const DUMMY:bool>()->(Histogram<Trial>,usize,usize,u32,u32) {
    let mut endpoint=Law::default();
    let mut game=Law::default();
    let mut bad_endpoint=Law::default();
    let mut bad_game=Law::default();
    let mut early=0; let mut refused=0;
    let mut destinations=BTreeSet::new();
    for (seed,w) in SETUP {
        for word in 0usize..1<<ROUNDS {
            let tape=std::array::from_fn(|i| word & (1<<i) != 0);
            let (left,right)=coupled::<DUMMY>(seed,tape,false);
            endpoint.observe::<DUMMY>(left,w);
            let r=game.observe::<DUMMY>(right,w);
            if r.history.len()<ROUNDS {early+=w;} else {
                destinations.insert(r.history[5].signal.unwrap());
                if r.history[6].public_action=="Refused" {refused+=w;}
            }
            let (l,r)=coupled::<DUMMY>(seed,tape,true);
            bad_endpoint.observe::<DUMMY>(l,w);
            bad_game.observe::<DUMMY>(r,w);
        }
    }
    let endpoint_ref=reference::<DUMMY>(if DUMMY {Sampler::Ideal} else {Sampler::Real});
    let game_ref=reference::<DUMMY>(Sampler::Driver);
    assert!(endpoint==endpoint_ref && game==game_ref);
    assert!(bad_game==game_ref);
    assert!(bad_endpoint.trials!=endpoint_ref.trials && bad_endpoint.complete!=endpoint_ref.complete);
    assert!(bad_endpoint.views!=endpoint_ref.views);
    assert_eq!(game.trials.len(),2*(1<<ROUNDS));
    assert_eq!(game.trials.values().sum::<u32>(),1024);
    assert!(early>0 && refused>0 && early+refused<1024 && destinations==BTreeSet::from([0,1]));
    (game.trials,endpoint.views.len(),game.views.len(),early,refused)
}
fn main(){
    let (left_trials,a,b,stop_l,retry_l)=check::<false>();
    let (right_trials,c,d,stop_r,retry_r)=check::<true>();
    assert_eq!(left_trials,right_trials);
    println!("{{\"round_budget\":8,\"setup_weights\":[1,3],\"fair_tapes_per_seed\":256,\"mass_per_arm\":1024,\"distinct_complete_trials\":512,\"verified_within_arm_projections\":4,\"distinct_view_counts\":[{a},{b},{c},{d}],\"stopped_game_mass\":[{stop_l},{stop_r}],\"refused_game_retry_mass\":[{retry_l},{retry_r}],\"current_bit_control\":\"both endpoint trial and view laws differ, both game projections preserved\"}}");
}
