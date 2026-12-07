use application_scheduler::{
    admit_resident, application_frame::Transfer, application_lane::{Digest, Side},
    flight_sessions as ports, Event, Outcome, ReleaseMode, Scheduler, WireController,
};
use confined_boundary::{composition::Handler, source_transport_handoff::pool::{Command as Local, Pool}, Completion, noise_nk::Channel};
use ports::first_read_pool::flight_stream::{
    flight_history::query_driver::{Action, Command, Feedback, Input}, Transfer as First,
};
use ports::{Publication, SendResult};
use snow::{params::{CipherChoice, DHChoice, HashChoice}, resolvers::{CryptoResolver, DefaultResolver},
    types::{Cipher, Dh, Hash, Random}};
use snow_traffic::{Cofactor, SnowGame};
mod memory;
mod noise;
mod snow_traffic;

struct Fixed([u8;32]);
impl Random for Fixed {
    fn try_fill_bytes(&mut self, dest:&mut[u8])->Result<(),snow::Error>{
        assert_eq!(dest.len(),32);
        dest.copy_from_slice(&self.0);
        Ok(())
    }
}
impl CryptoResolver for Fixed {
    fn resolve_rng(&self)->Option<Box<dyn Random>>{Some(Box::new(Fixed(self.0)))}
    fn resolve_dh(&self,n:&DHChoice)->Option<Box<dyn Dh>>{DefaultResolver.resolve_dh(n)}
    fn resolve_hash(&self,n:&HashChoice)->Option<Box<dyn Hash>>{DefaultResolver.resolve_hash(n)}
    fn resolve_cipher(&self,n:&CipherChoice)->Option<Box<dyn Cipher>>{DefaultResolver.resolve_cipher(n)}
}
fn provider(key:[u8;32])->noise::Primitives {
    noise::Primitives::new(Box::new(Fixed(key))).unwrap()
}
struct Sha;
impl Digest for Sha {fn digest(bytes:&[u8])->[u8;32]{snow_traffic::digest(bytes)}}
struct Answer;
impl Handler for Answer {
    fn invoke(&mut self,body:&[u8],dest:&mut[u8])->Completion{
        assert_eq!(body,b"private input");
        dest[..6].copy_from_slice(b"result");
        Completion::Complete(6)
    }
}
type Native = Channel<noise::Primitives>;
type Machine = Scheduler<SnowGame,Cofactor,Sha>;
type Wire<'a> = WireController<'a,SnowGame,Cofactor,Sha,Native,Native,Answer>;

fn bootstrap(pool:&mut Pool<noise::Primitives>,contexts:&[usize;2],different_source:bool)->Machine{
    let mut m=Scheduler::new(SnowGame::new(true).0,2,2);
    assert!(matches!(m.setup(Command::Ask(Input::Start,0)),Action::Forward(_)));
    assert_eq!(m.setup(Command::Feedback(Input::Start,0,Feedback::Output)),Action::Recorded);
    for c in 0..2 {
        assert_eq!(m.setup(Command::Epoch),Action::Enrolled(c));
        for ch in [Input::Context,Input::Prologue] {
            assert!(matches!(m.setup(Command::Ask(ch,c)),Action::Forward(_)));
            assert_eq!(m.setup(Command::Feedback(ch,c,Feedback::Output)),Action::Recorded);
        }
        assert!(m.open_responder(c));
    }
    let mut first=Vec::new();
    for (a,&c) in contexts.iter().enumerate() {
        assert_eq!(m.setup(Command::Attempt(c)),Action::Enrolled(a));
        let binding=snow_traffic::digest(&(c as u64).to_be_bytes());
        let static_key=snow_traffic::seed(b"responder static",c,0);
        let local_client=snow_traffic::seed(b"initiator ephemeral",c,if different_source && a==1 {0} else {a});
        let local_server=snow_traffic::seed(b"responder ephemeral",c,0);
        assert_eq!(pool.enroll(provider(local_client),provider(local_server),&static_key,&binding),Some(a));
        assert!(matches!(m.initiate(a),Publication::Started(_, _)));
        let mut buf=Vec::new();
        while let Some(n)=m.next_write(Side::Client,a){
            let SendResult::Bytes(bytes)=m.write_first(a,First::Progress(n.min(5))) else {panic!()};
            buf.extend(bytes);
        }
        if !different_source || a!=1 { assert_eq!(pool.emitted_flight(a).unwrap(),buf[4..]); }
        assert!(m.first_flush(a,true));
        first.push(buf);
    }
    for a in [1,0]{
        let c=contexts[a];
        let mut off=0;
        while let Some(n)=m.next_read(Side::Server,c){
            let end=off+n.min(7);
            assert!(m.read_first(c,First::Progress(&first[a][off..end])));
            off=end;
        }
        assert_eq!(off,first[a].len());
        assert!(m.respond(c).unwrap().matched);
        pool.step(a,Local::Respond);
        let mut second=Vec::new();
        while let Some(n)=m.next_write(Side::Server,c){
            let Outcome::Bytes(b)=m.step(Side::Server,c,Event::Write(Transfer::Progress(n.min(6)))) else{panic!()};
            second.extend(b);
        }
        if !different_source || a!=1 {assert_eq!(pool.emitted_flight(a).unwrap(),second[4..]);}
        assert!(matches!(m.step(Side::Server,c,Event::Flush(true)),Outcome::Applied(true)));
        let mut off=0;
        while let Some(n)=m.next_read(Side::Client,a){
            let end=off+n.min(5);
            assert!(matches!(m.step(Side::Client,a,Event::Read(Transfer::Progress(&second[off..end]))),Outcome::Applied(true)));
            off=end;
        }
        assert_eq!(off,second.len());
        assert!(matches!(m.step(Side::Client,a,Event::Dispatch),Outcome::Applied(true)));
    }
    for a in [0,1] {pool.step(a,Local::Finish);}
    m
}

fn transfer(wire:&mut Wire<'_>,side:Side,other:Side){
    let mut data=Vec::new();
    while let Some(n)=wire.next_write(side){
        let Outcome::Bytes(b)=wire.wire(side,Event::Write(Transfer::Progress(n.min(5)))) else{panic!()};
        data.extend(b);
    }
    assert!(matches!(wire.wire(side,Event::Flush(true)),Outcome::Applied(true)));
    let mut off=0;
    while let Some(n)=wire.next_read(other){
        let end=off+n.min(7);
        assert!(matches!(wire.wire(other,Event::Read(Transfer::Progress(&data[off..end]))),Outcome::Applied(true)));
        off=end;
    }
    assert_eq!(off,data.len());
}
fn exercise(different:bool){
    let mut pool=Pool::new();
    let mut m=bootstrap(&mut pool,&[1,0],different);
    let id=[0;8];
    // Return the same owned scheduler and keep both resident rows on each failure.
    for (a,c,limit) in [(0,0,64),(1,1,64),(8,1,64),(0,1,61441)] {
        m=admit_resident(m,&mut pool,a,c,Answer,id,limit,32).err().unwrap();
        assert!(pool.fresh_ref(0).is_some() && pool.fresh_ref(1).is_some());
    }
    let chosen=if different {
        m=admit_resident(m,&mut pool,1,0,Answer,id,64,32).err().unwrap();
        assert!(pool.fresh_ref(1).is_some());
        0
    } else {1};
    let mut owner=admit_resident(m,&mut pool,chosen,1-chosen,Answer,id,64,32).ok().unwrap();
    assert!(pool.fresh_ref(chosen).is_none() && pool.fresh_ref(1-chosen).is_some());
    assert!(matches!(owner.request(b"private input"),Outcome::Applied(true)));
    transfer(&mut owner.controller(),Side::Client,Side::Server);
    owner.serve(ReleaseMode::Record);
    transfer(&mut owner.controller(),Side::Server,Side::Client);
    owner.controller().finish();
    let mut wire=owner.controller();
    transfer(&mut wire,Side::Client,Side::Server);
    assert!(matches!(wire.wire(Side::Server,Event::Dispatch),Outcome::Applied(true)));
    let delivered=owner.deliver().unwrap();
    assert_eq!(delivered.record,[&[2u8][..],&id,&[0],b"result"].concat());
}
fn main(){
    exercise(false);
    exercise(true);
    println!("2 protected deliveries, 4 interleaved pairs, 9 rejected admissions restored both books");
}
