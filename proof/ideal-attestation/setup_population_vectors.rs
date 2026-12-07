// Reuse the frozen toy packet/issuer implementations to execute the new collector.
mod fixture {
    include!("sequential_packet_vectors.rs");
    use reached_packet_application::{
        reached_driver::Row, sequential_driver::{Draw,Reached}, setup_population_application::collect,
    };
    struct Sample;
    impl Draw<u16,u8,Port<3>,Agent> for Sample {
        type Entropy=(bool,bool,u64);
        type Authority=Authority;
        type Script=KeyPolicy;
        type Format=Public;
        fn policy()->KeyPolicy { unreachable!("erased specification") }
        fn limit()->usize { unreachable!("erased specification") }
        fn project(_:(bool,bool,u64))->Row<u16,usize>{unreachable!("erased specification")}
        fn draw(x:&(bool,bool,u64))->Reached<u16,Port<3>> {
            let policy=KeyPolicy{base:Request{challenge:vec![9;32],deployment:[[8;32];4],request:9,response:8},cap:2,stop:255};
            let log=Rc::new(RefCell::new(Vec::new()));
            let port=Port::<3>{log,silent_second:x.1};
            let mut authority=Authority{deny_second:x.0};
            let mut words=vec![x.2];words.extend((10..18).rev());
            let (reached,t)=acquire::<u16,u8,Agent,_,_,_,Public>(3,1,&policy,2,&mut authority,&mut Challenges::new(),port,words);
            assert_eq!(t.attempts.len(),2);assert!(matches!(t.attempts[0].status,Status::Ready(_)));
            assert!(t.attempts.iter().all(|a|a.request.challenge==vec![9;32]));
            if x.0 {assert_eq!(t.end,End::Terminal);assert!(matches!(t.attempts[1].status,Status::Denied));}
            else if x.1 {assert_eq!(t.end,End::Terminal);assert!(matches!(t.attempts[1].status,Status::PrologueSilent(_)));}
            else{assert_eq!(t.end,End::Limit);assert!(matches!(t.attempts[1].status,Status::Ready(_)));}
            reached
        }
    }
    pub fn run(){
        let empty=collect::<u16,u8,_,Agent,Sample>(&[]);assert!(empty.is_empty());
        let tickets=[(false,false,44),(true,false,10),(false,true,20),(false,false,99)];
        for flip in [false,true]{
            let records=collect::<u16,u8,_,Agent,Sample>(&tickets);
            assert_eq!(records.len(),tickets.len());
            for (r,(deny,silent,_)) in records.into_iter().zip(tickets){
                let (vote,q)=finish::<u16,u8,Agent,_>(r,1,1,&[false],flip);
                assert_eq!(vote,flip^(deny||silent));assert_eq!(q.calls.len(),if deny{4}else if silent{5}else{6});
            }
        }
        println!("8 reached suffix votes on 4 recorded sequential setup tickets; empty collection checked");
    }
}
fn main(){fixture::run();}
