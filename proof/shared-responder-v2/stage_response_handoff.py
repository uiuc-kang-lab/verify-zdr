"""Retain each privately computed response on its authenticated application seat."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
INPUTS = tuple(HERE / name for name in (
    "stage_response_handoff.py", "response_preparation.rs.in", "submit_prepared_real.rs.in",
    "submit_prepared_causal.rs.in"))
DELTAS = {"owned_application": 5, "committed_application": 4}


def once(source, old, new):
    if source.count(old) != 1:
        raise ValueError("unexpected response handoff source: " + old[:60])
    return source.replace(old, new)


def attach(root, committed=False):
    app = once(root.read_text(), "pub struct Work<H:Checkpoint> {",
               "pub struct Work<H:Checkpoint> {\n    prepared:Option<Produced<H>>,")
    app = once(app, "impl<H:Checkpoint> Work<H> {", """impl<H:Checkpoint> Work<H> {
    pub closed spec fn prepared(&self)->Option<Produced<H>> {self.prepared}""")
    app = once(app, "        let o=self.order();\n", """        let o=self.order();
        &&& (self.prepared() matches Some(p) ==> {
            &&& self.attempted_response() && self.grant().is_some() && self.response().is_none()
            &&& p.valid(o.request(),o.ep().response)
        })
""")
    step = root.with_name("application_steps.rs.in")
    src = once(step.read_text(), "Account::Active(Work{incoming:", "Account::Active(Work{prepared:None,incoming:")
    name = "fn respond_with_size(" if committed else "pub fn respond("
    start = src.index("    " + name)
    end = src.index("\n    fn client_receive(", start)
    old = src[start:end]
    signature, body = old.split("\n    {\n", 1)
    operand = "w.order().response_packet()" if committed else "p.bytes()"
    prediction = "final(self).prediction()==old(self).prediction()," if committed else ""
    common = (HERE / "response_preparation.rs.in").read_text()
    common = once(common, "PREDICTION_KEPT", prediction)
    common = once(common, "SUBMISSION_OPERAND", operand)
    wrapper = (HERE / ("submit_prepared_causal.rs.in" if committed else "submit_prepared_real.rs.in")).read_text()

    arg = ",choice:Option<u32>" if committed else ""
    extra = """
            old(self).pending(socket).is_some() ==> {
                let w=final(self).seats()[socket as int].account()->Active_0;
                let previous=old(self).seats()[socket as int].account()->Active_0;
                &&& w.order().prediction().response_body==choice.unwrap_or(previous.order().prediction().response_body)
                &&& w.order().prediction().request_body==previous.order().prediction().request_body
            },
""" if committed else ""
    head = f"""    fn finish_prepared(&mut self,socket:usize{arg})->(out:Outcome)
        requires old(self).valid(),
        ensures final(self).prepared_return(old(self),socket,out), {prediction}{extra}
    {{
        if !self.has_prepared(socket) {{return Outcome::Waiting;}}
        let Account::Active(w)=&mut self.seats[socket].account else{{unreachable!()}};
        let Some(p)=w.prepared.take() else{{unreachable!()}};
        let ghost before=self.hub.clients().log();
        let ep=w.order.ep;
"""
    if committed:
        head += "        if let Some(size)=choice { w.order.prediction.response_body=size; }\n"
    producer = "        let p=owned_records::produce(&mut self.handler,&w.order.request,ep.response);\n"
    if body.count(producer) != 1:
        raise ValueError("response handler call changed")
    finish = head + body.split(producer)[1]
    choice = ",choice" if committed else ""
    synchronous = signature + f"""
    {{
        if !self.prepare_response(socket) {{return Outcome::Waiting;}}
        let ghost produced=*self;
        let out=self.finish_prepared(socket{choice});
        proof {{
            assert forall|i:int| 0<=i<old(self).seats().len() && i!=socket implies
                #[trigger] self.seats()[i]==old(self).seats()[i] by {{
                    assert(produced.seats()[i]==old(self).seats()[i]);
                }}
        }}
        out
    }}
"""
    if not committed:
        first = app.index("    pub fn observed_response(")
        last = app.index("\n    }\n}\n}",first) + len("\n    }")
        recorder = app[first:last]
        for old_text,new_text in (
            ("fn observed_response(", "fn observed_prepared("),
            (".response_call(old(self),", ".prepared_return(old(self),"),
            ("old(self).response_due(decision.socket())", "old(self).pending(decision.socket()).is_some()"),
            ("self.respond_real_cut(enabled,decision)", "self.submit_prepared_real(enabled,decision.address())"),
            ("m.submitted().last().0.channel==Input::ResponderSend", """m.submitted().last().0.channel==Input::ResponderSend
                &&& (m.submitted().last().1 matches Payload::Response(v,false)
                    && v@==old(self).pending(decision.socket()).unwrap().bytes())"""),
        ):
            recorder = once(recorder,old_text,new_text)
        app = app[:last] + "\n" + recorder + app[last:]
    root.write_text(app)
    step.write_text(src[:start] + common + "\n" + wrapper + "\n" + finish + "\n" + synchronous + src[end:])
