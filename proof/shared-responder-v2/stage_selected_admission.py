"""Gate model preparation using the same public transition that consumes a ResponderFlight."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "selected_admission.rs.in"
INPUTS = (Path(__file__), SOURCE)


def once(source, old, new):
    if source.count(old) != 1:
        raise ValueError("changed preparation or admission source")
    return source.replace(old, new)


def attach(entries):
    p = entries["query_driver"][0]
    p.write_text(p.read_text() + """
verus! {
impl Driver {
    pub fn responder_available(&self, ctx: usize) -> (b: bool)
        requires self.valid(),
        ensures b == (self.snapshot().eval(Command::Ask(Input::ResponderFlight,ctx)).1 is Forward),
    {
        self.allowed(Input::ResponderFlight, ctx)
    }
}
}
""")
    p = entries["wire_origin"][0]
    p.write_text(p.read_text() + """
verus! {
impl<O:IssuedOracle> Relay<O> {
    pub fn responder_available(&self, ctx: usize) -> (b: bool)
        requires self.valid(),
        ensures forall|first:[u8;48]| b == #[trigger] permitted(self.schedule(),self.log(),ctx,Payload::Peer(first),None),
    {
        !self.fault && self.driver.responder_available(ctx)
    }
}
}
""")
    p = entries["run_custody"][0]
    p.write_text(p.read_text() + """
verus! {
impl<G:RawPort,R:ApplicationRoute> Run<G,R> {
    pub fn responder_available(&self, ctx: usize) -> (b: bool)
        requires self.valid(),
        ensures forall|first:[u8;48]| b == #[trigger] wire_origin::permitted(self.relay().schedule(),self.relay().log(),ctx,Payload::Peer(first),None),
    {
        self.relay.responder_available(ctx)
    }
}
}
""")
    route = entries["run_custody"][0].with_name("run_route.rs.in")
    source = route.read_text()
    reply_contract = '            out.1.is_some()==(out.0 matches Some((GameAnswer::External(_),_))),'
    charge = """            (out.0.is_some() && arg is Peer) ==> ({
                let row=final(self).raw().last().0;let entry=issued_outputs::opaque_challenger::event(id,arg->Peer_0);
                &&& row.port==entry.port && row.address==entry.address && row.value==entry.value
                &&& query_driver::calls(wire_origin::charged(final(self).relay().log()),Input::ResponderFlight)
                    ==query_driver::calls(wire_origin::charged(old(self).relay().log()),Input::ResponderFlight)+1
            }),
"""
    source = once(source, reply_contract, charge + reply_contract)
    after_call = "            issued_outputs::issued_public::history(&self.relay);\n            assert(xs.is_prefix_of(self.raw()));"
    record_call = """            issued_outputs::issued_public::history(&self.relay);
            if reply.is_some() && arg is Peer {
                let at=self.relay.log().last().0;
                query_driver::submitted_address(old(self).relay().schedule(),at,id,Input::ResponderFlight);
                let previous=wire_origin::charged(old(self).relay().log());
                assert(wire_origin::charged(self.relay().log()) =~= previous.push(at));
                query_driver::submitted_count(previous,at,Input::ResponderFlight);
                let i=self.raw().len() as int-1;
                assert(self.raw()[i].0.port==at.channel && self.raw()[i].0.value==issued_inputs::tuple(arg));
            }
            assert(xs.is_prefix_of(self.raw()));"""
    start = source.index("    pub fn traffic(&mut self,")
    route.write_text(source[:start] + once(source[start:], after_call, record_call))

    dispatch = entries["run_custody"][0]
    owner_contract = "            out.0 matches Some((a,owner)) ==> owner==Owner::Missing"
    charge = charge.replace("(out.0.is_some() && arg is Peer)", "out.0.is_some()")
    charge = charge.replace("event(id,arg->Peer_0)", "event(ctx,*first)")
    dispatch.write_text(once(dispatch.read_text(), owner_contract, charge + owner_contract))

    p = entries["owned_application"][0].with_name("anonymous_selected.rs")
    code = p.read_text()
    begin = code.index("    let program=match run.anonymous_profile(ctx)")
    last_call = "    run.anonymous_traffic(ctx,first,program)"
    end = code.index(last_call + "\n}", begin) + len(last_call)
    delegate = "    let (res, _) = counted::<G,P,D,C,K,F>(run,ctx,first,primitive,cache,buffers,cancel);\n    res"
    p.write_text(code[:begin] + delegate + code[end:] + "\n" + SOURCE.read_text())


CONTROLS=(
    ("prepare_a_model_on_a_spent_lane","owned_application","anonymous_selected.rs","anonymous_selected","counted",
     "if !run.responder_available(ctx) {","if false {"),
    ("leave_failed_construction_uncharged","owned_application","anonymous_selected.rs","anonymous_selected","counted",
     "match h {Some(h)=>", "if h.is_none() {proof {prepared=false;}}\n            match h {Some(h)=>"),
    ("accept_the_wrong_responder_phase","query_driver","query_driver.rs",None,"Driver::responder_available",
     "self.allowed(Input::ResponderFlight, ctx)","self.allowed(Input::ResponderReceive, ctx)"),
)
