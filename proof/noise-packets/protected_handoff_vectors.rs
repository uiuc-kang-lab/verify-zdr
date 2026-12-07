// The erased recorder deliberately accepts arbitrary second packets. Admission
// must therefore be established by the observed bytes and original enrollment.
use application_scheduler::{PrivateOwner,ProtectedConversation,TranscriptTransport};
type Qualified = ProtectedConversation<Recorder,Identity,TestDigest,Retained,Retained,PrivateHandler>;
struct Retained([[u8;48];2]);
impl TranscriptTransport for Retained {
    fn handshake_packets(&self)->[[u8;48];2]{self.0}
}
impl Transport for Retained {
    fn open(&mut self,c:&[u8],p:&mut[u8])->Result<usize,Failure>{PrivateTransport.open(c,p)}
    fn seal(&mut self,p:&[u8],c:&mut[u8])->Result<usize,Failure>{PrivateTransport.seal(p,c)}
}
thread_local! {static REPEAT_FIRST:std::cell::Cell<bool>=const{std::cell::Cell::new(false)};}
fn repeat_key(c:Call)->[u8;32] {
    [if REPEAT_FIRST.get() {0} else {c.session as u8};32]
}
fn pair(first:&[u8],second:&[u8])->[[u8;48];2] {
    assert_eq!(first.len(),52);
    assert_eq!(second.len(),52);
    [first[4..].try_into().unwrap(),second[4..].try_into().unwrap()]
}

fn scenario(which:&str) {
    REPEAT_FIRST.set(which=="ambiguous-first");
    let (mut scheduler,_)=configured(&[1,1,0]);
    REPEAT_FIRST.set(false);
    let first_a=first_wire(&mut scheduler,0,true);
    let first_b=first_wire(&mut scheduler,1,true);
    let first_c=first_wire(&mut scheduler,2,true);
    let chosen = if which=="other-attempt-success" {1} else {0};
    let original=if chosen==0 {first_a} else {first_b.clone()};
    let mut inbound=original.clone();
    if matches!(which,"modified-first-as-client"|"modified-first-as-service") {inbound[51]^=1;}
    // The cofactor class still hits after changing only the authentication tag.
    first_read(&mut scheduler,1,&inbound,true);
    let actual=drain(&mut scheduler,Server,1,true);
    let mut inbound_second=actual.clone();
    if matches!(which,"spoofed-finish"|"spoofed-responder") {inbound_second[51]^=1;}
    let attempt=if matches!(which,"wrong-attempt-original"|"wrong-attempt-foreign") {1} else {chosen};
    body(&mut scheduler,Client,attempt,&inbound_second);
    assert_eq!(scheduler.status(Client,attempt), Position::Application(Stage::RequestInput));
    first_read(&mut scheduler,0,&first_c,true);
    let foreign=drain(&mut scheduler,Server,0,true);
    let transcript=match which {
        "wrong-attempt-foreign" =>pair(&first_b,&actual),
        "modified-first-as-service" =>pair(&inbound,&actual),
        "spoofed-responder" =>pair(&original,&inbound_second),
        _=>pair(&original,&actual),
    };
    let mut client=transcript;
    let mut service=transcript;
    match which {
        "client-first" => client[0][0]^=1,
        "client-second" => client[1][47]^=1,
        "service-first" => service[0][47]^=1,
        "service-second" => service[1][0]^=1,
        "wrong-context" => {client=pair(&first_c,&foreign);service=client;},
        _=>{}
    }
    let ctx=if which=="wrong-context"{0}else{1};
    let handler=PrivateHandler{calls:Rc::new(RefCell::new(Vec::new())),completion:Completion::Failed};
    let result=Qualified::protect(scheduler,attempt,ctx,Retained(client),Retained(service),handler,*b"client-A",64,32);
    assert_eq!(result.is_some(),matches!(which,"success"|"other-attempt-success"),"{which}");
    if let Some(mut ticket)=result {assert!(matches!(ticket.request(b"origin-bound"),Outcome::Applied(true)));}
}
fn main() {
    let cases=["success","other-attempt-success","wrong-context","wrong-attempt-original","wrong-attempt-foreign",
        "ambiguous-first","modified-first-as-client","modified-first-as-service","spoofed-finish","spoofed-responder",
        "client-first","client-second","service-first","service-second"];
    for case in cases {scenario(case);}
    println!("2 protected admissions, 12 handoff rejections, permissive finish oracle, 3 attempts over 2 contexts");
}
