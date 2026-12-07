// Ordinary fixture port. Each row is acquired once and its retained driver is consumed by the bridge.
mod exercise {
    include!("sequential_packet_vectors.rs");
    use reached_packet_application::{attempt_event_format as events,attempt_observer_bridge as bridge};

    fn row<const H:usize,const SIDE:u8>(cap:usize,deny:bool,silent:bool,flip:bool,rounds:usize)->(u16,bool,usize,usize){
        let log=Rc::new(RefCell::new(Vec::new()));
        let port=Port::<SIDE>{log:log.clone(),silent_second:silent};
        let policy=KeyPolicy{base:Request{challenge:vec![9;32],deployment:[[8;32];4],request:9,response:8},cap,stop:7};
        let mut issuer=Authority{deny_second:deny};
        let (r,d)=events::acquire::<H,_,_,_>(3,1,&policy,&mut issuer,&mut Challenges::new(),port,(10..19).rev().collect());
        let before=log.borrow().len();
        let bits=vec![false;rounds];
        let (label,pass,queue)=bridge::finish::<H,_,_>(r,&d,&policy,rounds,1,&bits,flip);
        assert_eq!(queue.calls.len(),log.borrow().len());
        (label,pass,before,queue.calls.len())
    }
    pub fn exercise_bridge(){
        assert_eq!(row::<2,3>(2,false,false,false,1),(1,false,5,6));
        assert_eq!(row::<2,3>(2,true,false,false,1),(2,true,4,4));
        assert_eq!(row::<2,3>(2,false,true,true,1),(2,false,5,5));
        assert_eq!(row::<2,7>(2,false,false,false,1),(0,false,3,3));
        assert_eq!(row::<0,3>(2,false,false,false,1),(0,false,0,0));
        assert_eq!(row::<2,3>(0,false,false,true,1),(0,true,0,0));
        println!("ready 1 5 6\ndenied 2 4 4\nsilent-flipped 2 5 5\npolicy 0 3 3\nempty-limit 0 0 0\nempty-policy 0 0 0");
    }
}
fn main(){exercise::exercise_bridge();}
