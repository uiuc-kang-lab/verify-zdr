// Small public-port exercise of the new executable acquisition entry points.
extern crate reached_packet_application as recorded_setup_export;
#[path="recorded_setup_export_json.rs"] mod wire;
mod exercise {
    include!("sequential_packet_vectors.rs");
    use reached_packet_application::{
        initial_application::{self as app,Derived,Source},
        packet_reduction::Seed,
        recorded_setup_export::{self as capture,Document,PublicRow,Ticket,U16},
        sequential_driver::{Draw,Reached},
    };
    use std::cell::Cell;

    struct Example { origin:u64, deny:bool, silent:bool, acquisitions:Cell<usize> }
    struct Provider;

    fn common_policy()->KeyPolicy {
        KeyPolicy{base:Request{challenge:vec![9;32],deployment:[[8;32];4],request:9,response:8},cap:2,stop:7}
    }
    fn initializer(x:&Example)->Ticket<Authority,Port<3>> {
        Ticket{authority:Authority{deny_second:x.deny},challenges:Challenges::new(),
            port:Port{log:Rc::new(RefCell::new(Vec::new())),silent_second:x.silent},words:(x.origin..x.origin+9).rev().collect()}
    }
    impl Source<u16,u8,Port<3>,Agent> for Provider {
        type Entropy=Example;
        type Authority=Authority;
        type Script=KeyPolicy;
        type Format=Public;
        type Codec=U16;
        fn policy()->KeyPolicy{unreachable!("erased public policy specification")}
        fn limit()->usize{unreachable!("erased limit specification")}
        fn initial(_:Example)->Seed<usize>{unreachable!("erased initial-seed specification")}
        fn public(_:Example)->PublicRow<u16>{unreachable!("erased public-row specification")}
        fn acquire(x:&Example)->(Reached<u16,Port<3>>,Document){
            x.acquisitions.set(x.acquisitions.get()+1);
            let mut i=initializer(x);
            capture::acquire::<u16,u8,_,_,Agent,_,Public,U16>(3,1,&common_policy(),2,&mut i.authority,&mut i.challenges,i.port,i.words)
        }
    }
    pub fn verify_source(){
        let cases=[(10,false,false),(29,false,false),(10,true,false),(29,false,true)];
        let inputs=cases.map(|(origin,deny,silent)|Example{origin,deny,silent,acquisitions:Cell::new(0)});
        let captured=app::collect::<u16,u8,_,Agent,Provider>(&inputs);
        let supplied=app::collect_initializers::<u16,u8,_,Agent,Provider>(&inputs,inputs.iter().map(initializer).collect(),&common_policy(),2,3,1);
        assert_eq!(captured.documents.len(),inputs.len());
        assert_eq!(supplied.documents.len(),inputs.len());
        assert_eq!(super::wire::row(&captured.documents[0],1),super::wire::row(&captured.documents[1],1));
        let mut rows=captured.documents.iter().zip(&supplied.documents);
        for (i,x) in inputs.iter().enumerate(){
            let (a,b)=rows.next().unwrap();assert_eq!(super::wire::row(a,1),super::wire::row(b,1));
            assert_eq!(x.acquisitions.get(),1);assert_eq!(a.handoff,!x.deny&&!x.silent);
            assert_eq!(a.attempts.len(),2);let result=a.attempts[1].result;
            assert_eq!(result,if x.deny{11}else if x.silent{15}else{18});
            let count=a.attempts.iter().map(|a|a.packets.len()).sum::<usize>();
            assert_eq!(count,if x.deny{4}else{5});
            for flip in [false,true]{
                let retained=<Derived<Provider> as Draw<u16,u8,_,Agent>>::draw(&inputs[i]);
                let (vote,q)=finish::<u16,u8,Agent,_>(retained,1,1,&[false],flip);
                assert_eq!(q.calls.len(),count+usize::from(a.handoff));
                assert_eq!(vote,flip^(!a.handoff));
            }
            assert_eq!(x.acquisitions.get(),3);
        }
        let empty=app::collect::<u16,u8,Port<3>,Agent,Provider>(&[]);
        assert!(empty.reached.is_empty() && empty.documents.is_empty());
        println!("4 public source/initializer document comparisons, 8 retained suffix executions, 1 empty batch");
    }
}
fn main(){exercise::verify_source();}
