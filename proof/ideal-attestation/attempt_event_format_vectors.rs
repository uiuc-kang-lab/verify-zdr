// Reuse the earlier toy issuer and the ordinary packet port unchanged.
extern crate reached_packet_application as recorded_setup_export;
#[path="recorded_setup_export_json.rs"] mod wire;
mod exercise {
    include!("sequential_packet_vectors.rs");
    use reached_packet_application::{recorded_setup_export::Ticket,attempt_event_format::{self as export,Event}};
    use std::fmt::Write;

    struct Switch{high:bool,a:Port<3>,b:Port<7>}
    impl PacketPort for Switch{
        type State=usize;
        fn state(&self)->usize{self.a.log.borrow().len()}
        fn invocations(&self)->Seq<pe::Wire>{unreachable!("erased specification")}
        fn game()->pe::PacketOracle<usize,u64>{unreachable!("erased specification")}
        fn invoke(&mut self,c:Call,address:Address,args:Arguments,word:u64)->Option<Vec<u8>>{
            if self.high{self.b.invoke(c,address,args,word)}else{self.a.invoke(c,address,args,word)}
        }
    }
    fn input(high:bool,deny:bool,silent:bool)->(Ticket<Authority,Switch>,Log){
        let log=Rc::new(RefCell::new(Vec::new()));
        let port=Switch{high,a:Port{log:log.clone(),silent_second:silent},b:Port{log:log.clone(),silent_second:silent}};
        let t=Ticket{authority:Authority{deny_second:deny},challenges:Challenges::new(),port,words:(10..19).rev().collect()};
        (t,log)
    }
    pub fn verify(){
        let policy=KeyPolicy{base:Request{challenge:vec![9;32],deployment:[[8;32];4],request:9,response:8},cap:2,stop:7};
        // One public policy, issuer algorithm, format, configuration and limit.
        // These integers are explicit multiplicities for this toy law.
        let cases=[(false,false,false,3),(false,true,false,2),(false,false,true,1),(true,false,false,1),(false,false,false,0)];
        let (tickets,logs):(Vec<_>,Vec<_>)=cases.iter().map(|&(h,d,s,_)|input(h,d,s)).unzip();
        let batch=export::collect::<2,_,_,_>(tickets,&policy,3,1);
        let mut lines=Vec::new();
        for (i,(reached,d)) in batch.reached.into_iter().zip(batch.documents).enumerate(){
            let (high,deny,silent,weight)=cases[i];let counted=logs[i].borrow().len();
            assert_eq!(counted,if high{3}else if deny{4}else{5});
            assert_eq!(d.attempts.len(),if high{1}else{2});
            assert_eq!(d.attempts[0].result,18);
            let last=d.attempts.last().unwrap();
            assert_eq!(last.result,if deny{11}else if silent{15}else{18});
            assert_eq!(d.end,if high{1}else if deny||silent{2}else{0});
            assert_eq!(d.handoff,!(high||deny||silent));
            assert_eq!(d.history.len(),d.attempts.len());
            assert_eq!(d.history.last().unwrap()[0],last.result);
            let calls:Vec<_>=d.attempts.iter().flat_map(|a|&a.packets).collect();
            assert_eq!(calls.len(),counted);
            if silent{assert_eq!(calls.last().unwrap().reply,None);}
            assert_eq!(d.attempts[0].offer.as_ref().unwrap().claim.key,[if high{7}else{3};32]);
            lines.push(super::wire::row(&d,weight));
            // Consume the same reached driver and port in the existing suffix.
            let (vote,q)=finish::<Event<2>,u8,Agent,_>(reached,1,1,&[false],false);
            assert_eq!(vote,deny||silent);assert_eq!(q.calls.len(),counted+usize::from(d.handoff));
            assert_eq!(logs[i].borrow().len(),q.calls.len());
        }
        // A genuine scheduler refusal with no epoch capacity, outside the law above.
        let (mut t,log)=input(false,false,false);
        let (_r,d)=export::acquire::<2,_,_,_>(0,1,&policy,&mut t.authority,&mut t.challenges,t.port,t.words);
        assert_eq!(d.attempts[0].result,6);assert_eq!(log.borrow().len(),1);
        assert_eq!(d.end,2);assert!(!d.handoff);
        let empty=export::collect::<2,Switch,Authority,_>(vec![],&policy,3,1);
        assert!(empty.reached.is_empty() && empty.documents.is_empty());
        let (mut t,l)=input(false,false,false);
        let (_,d)=export::acquire::<0,_,_,_>(3,1,&policy,&mut t.authority,&mut t.challenges,t.port,t.words);
        assert_eq!((d.end,d.handoff,d.history.len(),l.borrow().len()),(0,false,0,0));
        let stop=KeyPolicy{base:policy.base,cap:0,stop:7};
        let (mut t,l)=input(false,false,false);
        let (_,d)=export::acquire::<2,_,_,_>(3,1,&stop,&mut t.authority,&mut t.challenges,t.port,t.words);
        assert_eq!((d.end,d.handoff,d.history.len(),l.borrow().len()),(1,false,0,0));
        let mut output=String::new();
        write!(&mut output,r#"{{"version":1,"label_codec":"attempt-event-v1","scope":"deterministic toy acquisition","rows":[{}]}}"#,
            lines.join(",")).unwrap();println!("{output}");
    }
}
fn main(){exercise::verify();}
