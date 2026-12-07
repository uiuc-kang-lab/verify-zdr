"""Keep the original protected finish call's receipt-installation evidence on its public scheduler handle."""


def legacy(root):
    source = root.read_text()
    anchor = '(SharedOp::Finish,SharedOutcome::Progress)=>next.released()==prior.released()'
    if source.count(anchor) != 1:
        raise ValueError('different original protected finish transition')
    installation = """
            && (prior.position(Side::Client)!=Position::Application(Stage::Writing(application_frame::Phase::Receipt))
                && next.position(Side::Client)==Position::Application(Stage::Writing(application_frame::Phase::Receipt)) ==> {
                let cipher=prior.prefix(Side::Client).skip(4);
                let row=next.applications().last();
                &&& next.applications()==prior.applications().push(row)
                &&& row.0.channel==Input::InitiatorReceive && row.0.session==prior.attempt_id()
                &&& row.1 matches In::ReceiveResponse(bytes) && bytes@==cipher
                &&& row.2 matches Out::Receipt(digest) && next.receipt_wire()==application_frame::frame(digest@)
            })"""
    root.write_text(source.replace(anchor, anchor + installation))
    # Each consuming adapter returns the prophecy for the exact store borrowed by Ledger::public.
    source = root.read_text()
    insert = '    pub fn next(&self,side:Side,writing:bool)->Option<usize> requires self.view().valid(),'
    methods = """    pub fn close_without_event(self)
        ensures self.returned()==self.view(),
    {}

    pub fn finish_returned(self)
        requires self.view().valid(),
        ensures self.returned().valid(),
            if self.view().active(self.index()) {
                let k=self.index();
                &&& self.returned().active(k)
                &&& self.returned().entries()==self.view().entries().update(k as int,self.returned().entries()[k as int])
                &&& routed_private(self.view().at(k),self.returned().at(k),SharedOp::Finish,SharedOutcome::Progress)
            }else{self.returned()==self.view()},
    {
        self.all.apply(self.index,SharedOp::Finish);
    }

    pub fn wire_returned(self,side:Side,e:Event)->(out:(Outcome,Option<ReceiptWork>))
        requires self.view().valid(),
        ensures self.returned().valid(),
            if self.view().active(self.index()) {
                let k=self.index();
                &&& self.returned().active(k)
                &&& self.returned().entries()==self.view().entries().update(k as int,self.returned().entries()[k as int])
                &&& routed_private(self.view().at(k),self.returned().at(k),SharedOp::Wire(side,e),SharedOutcome::Wire(out.0,out.1))
            }else{self.returned()==self.view() && out==(Outcome::Unavailable,None)},
    {
        match self.all.apply(self.index,SharedOp::Wire(side,e)) {
            SharedOutcome::Wire(o,w)=>(o,w),_=>(Outcome::Unavailable,None),
        }
    }
"""
    if source.count(insert) != 1:
        raise ValueError('different terminal wire borrow')
    root.write_text(source.replace(insert, methods + insert))

CASES = (
    ("hash_the_framed_response_instead_of_its_ciphertext", "receipt_origin.rs", "receipt_origin", "finish",
     "ciphertext:prior.prefix(Side::Client).skip(4),digest:", "ciphertext:prior.prefix(Side::Client),digest:"),
    ("substitute_the_original_port_digest_for_the_v2_receipt", "receipt_origin.rs", "receipt_origin", "joined_digest",
     "let expected=C::digest(origin.ciphertext());\n        &&&", "let expected=origin.digest();\n        &&&"),
)
