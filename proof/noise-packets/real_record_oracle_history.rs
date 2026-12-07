// Private analysis-side mirror of the actual input and output at TrafficOracle::apply.
verus! {
pub enum InputView {Finish(FirstFlight),Request(Seq<u8>,bool),Response(Seq<u8>,bool),RequestWire(Seq<u8>),ResponseWire(Seq<u8>)}
pub enum OutputView {FinishOk,Cipher(Seq<u8>),Digest(Seq<u8>),Silent}
pub open spec fn input_view(x:In)->InputView {
    match x {In::Finish(f)=>InputView::Finish(f),In::Request(v,b)=>InputView::Request(v@,b),In::Response(v,b)=>InputView::Response(v@,b),
        In::ReceiveRequest(v)=>InputView::RequestWire(v@),In::ReceiveResponse(v)=>InputView::ResponseWire(v@)}
}
pub open spec fn output_view(x:Out)->OutputView {
    match x {Out::FinishOk=>OutputView::FinishOk,Out::Ciphertext(v)=>OutputView::Cipher(v@),
        Out::Receipt(h)=>OutputView::Digest(h@),Out::Silent=>OutputView::Silent}
}
pub open spec fn port_view(row:(Call,In,Out))->(Call,InputView,OutputView) {
    (row.0,input_view(row.1),output_view(row.2))
}
fn retained_input(x:&In)->(v:In) ensures input_view(v)==input_view(*x) {
    match x {
        In::Finish(f)=>In::Finish(*f), In::Request(b,f)=>In::Request(b.clone(),*f),
        In::Response(b,f)=>In::Response(b.clone(),*f), In::ReceiveRequest(b)=>In::ReceiveRequest(b.clone()),
        In::ReceiveResponse(b)=>In::ReceiveResponse(b.clone()),
    }
}
fn retained_output(x:&Out)->(v:Out) ensures output_view(v)==output_view(*x) {
    match x {Out::FinishOk=>Out::FinishOk, Out::Ciphertext(b)=>Out::Ciphertext(b.clone()),
        Out::Receipt(h)=>Out::Receipt(*h), Out::Silent=>Out::Silent}
}
impl<G:HandshakeOracle,P:PublicProjection> FlightHistory<G,P> {
    pub(crate) fn record_at(&self,i:usize)->(row:Option<&(Call,In,Out)>)
        requires self.valid(),
        ensures row.is_some()==(i<self.applications().len()), row matches Some(r) ==> port_view(*r)==port_view(self.applications()[i as int]),
    {if i<self.record_tape.len(){Some(&self.record_tape[i])}else{None}}
}
}
