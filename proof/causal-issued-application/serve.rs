// Staged in the protected bridge. This export copies only the ciphertext that the
// ordinary responder has already flushed. Protected records remain ghost state.
verus! {
pub struct Published<P:Primitives,N:Initiator,H:Handler> {
    owner:usize,bytes:Vec<u8>,call:Ghost<Call<P,N,H>>,base:Ghost<Seq<u8>>,
}
impl<P:Primitives,N:Initiator,H:Handler> Published<P,N,H>{
    pub closed spec fn owner(&self)->usize{self.owner}
    pub closed spec fn bytes(&self)->Seq<u8>{self.bytes@}
    pub closed spec fn call(&self)->Call<P,N,H>{self.call@}
    pub closed spec fn base(&self)->Seq<u8>{self.base@}
    pub fn ciphertext(&self)->(b:&[u8]) ensures b@==self.bytes(),{self.bytes.as_slice()}
    pub fn locator(&self)->(n:usize) ensures n==self.owner(),{self.owner}
    pub open spec fn authentic(&self)->bool {
        self.call().authentic() && self.call().live.tied(self.owner()) && self.bytes()==self.call().response
    }
}
pub fn run_posted<P:Primitives,N:Initiator,I:Io,H:Handler>(live:Local<Live<P,N>,I,H>,posted:crate::header::Forwarded)
    ->(r:Option<(Local<Awaiting<P,N,H>,I,H>,Published<P,N,H>)>)
    requires live.state().tied(live.owner()),live.handler().ready(),
    ensures r matches Some((p,v)) ==> p.owner()==live.owner() && v.owner()==live.owner() && v.authentic()
        && v.base()==posted.base() && v.call().request==posted.bytes() && v.call().live==live.state()
        && v.call().before==live.handler() && v.call().after==p.handler() && p.state().call()==v.call()
        && p.state().intact() && p.input()==live.input()+effects::frame(posted.bytes())
        && p.output()==live.output()+effects::frame(v.bytes()),
{
    if !posted.matches_owner(live.locator()){return None;}
    let owner=live.locator();
    let grant=match poll(live,owner,false){Poll::Ready(g)=>g,_=>return None};
    let ready=match application_posted(grant,&posted){Ok(p)=>p,Err(_)=>return None};
    let mut bytes=Vec::new();bytes.extend_from_slice(ready.state.cipher.as_slice());
    assert(bytes@ =~= ready.state.cipher@);
    let v=Published{owner,bytes,call:ready.state.call,base:Ghost(posted.base())};
    Some((ready,v))
}
}
