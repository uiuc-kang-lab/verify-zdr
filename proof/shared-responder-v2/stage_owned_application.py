"""Give the protected application access to the established socket's limits and packet port."""
import shutil

import check_client_stream as parent

HERE = parent.HERE
once = parent.stage.once
RECEIPT = HERE/"client-stream-evidence.json"


def stage(work):
    receipt = parent.parent.parent.reg.receipt(RECEIPT, "68a103dada0044d74e2c92720df4df26675235608fd98629d7a3225e67f098a7")
    _, entries = parent.stage.stage(work)
    if {n:parent.base.sha(p) for n,(p,_) in entries.items()} != receipt["staged_source_sha256"]:
        raise ValueError("different client stream graph")
    for n,h in receipt["staged_trees_sha256"].items():
        if parent.source_tree(entries[n][0].parent)!=h:
            raise ValueError("different client stream tree "+n)
    producer = entries["confined_producer"][0]
    text = producer.read_text()
    start = text.index("impl<'a,F:FnMut()->bool> Handler for Producer<'a,F>")
    end = text.index("/// The concrete producer", start)
    method = "fn invoke(&mut self,request:&[u8],output:&mut[u8])->(completion:Completion) {"
    section = once(text[start:end], method, method[:-1]+"""
        ensures final(self).weights()==old(self).weights(),final(self).shape()==old(self).shape(),
            allowed(old(self).weights(),old(self).shape(),request@,final(output)@,completion),
    {""")
    producer.write_text(text[:start]+section+text[end:])
    driver = entries["query_driver"][0]
    s = driver.read_text()
    first = """        &&& (cmd matches Command::Ask(Input::InitiatorFirst,id) ==> (a matches Action::Forward(call)
              ==> id<s.owners().len() && call==Call{channel:Input::InitiatorFirst,context:s.owners()[id as int],session:id}))"""
    driver.write_text(once(s, first, first+"""
        &&& (cmd matches Command::Ask(ch,id) ==> (a matches Action::Forward(call) ==> {
            &&& (client(ch) ==> id<s.owners().len() && call==Call{channel:ch,context:s.owners()[id as int],session:id})
            &&& (!client(ch) && traffic(ch) ==> call==Call{channel:ch,context:id,session:0})
        }))"""))
    for n,impl,spec,body in [
        ("query_driver","impl Driver","self.snapshot().owners()","self.attempts.slots[id].owner"),
        ("wire_origin","impl<O:IssuedOracle> Relay<O>","self.schedule().owners()","self.driver.context_of(id)"),
        ("run_custody","impl<G:RawPort,R:ApplicationRoute> Run<G,R>","self.relay().schedule().owners()","self.relay.context_of(id)"),
        ("approved_first","impl<'p,C:client::Primitives,G:RawPort,R:ApplicationRoute> Clients<'p,C,G,R>","self.run().relay().schedule().owners()","self.run.context_of(id)"),
    ]:
        with entries[n][0].open("a") as f:
            f.write("\nverus! {"+impl+" {pub fn context_of(&self,id:usize)->(ctx:usize) requires id<"+spec+".len(), ensures ctx=="+spec+"[id as int],{"+body+"}}}\n")
    path = entries["approved_first"][0]
    s = once(path.read_text(), "out.0 matches Some((a,_)) ==> (p matches Payload::Finish(f) ==> {",
             """out.0 matches Some((a,o)) ==> ({
                let at=final(self).log().last().0; let raw=final(self).raw().last();
                &&& (query_driver::client(at.channel) ==> id<old(self).approvals().len()
                    && at.context==old(self).approvals()[id as int].source().context && at.session==id)
                &&& (!query_driver::client(at.channel) ==> at.context==id && at.session==0)
                &&& raw.0.port==at.channel && raw.0.address==issued_inputs::replica(at) && raw.0.value==issued_inputs::tuple(p)
                &&& issued_outputs::interpret(raw.0,raw.1).0==issued_outputs::view(a)
                &&& o==match (p,a) {(Payload::Receive(ct),Answer::Quiet)=>wire_origin::grant(wire_origin::visible(old(self).log()),id,ct@),_=>Owner::Missing}
            }),
            out.0 matches Some((a,_)) ==> (p matches Payload::Finish(f) ==> {""")
    s = once(s, "if p is Finish && out.0.is_some()", "if out.0.is_some()")
    s = once(s, "Command::Ask(Input::InitiatorFinish,id)", "Command::Ask(p.port(),id)")
    path.write_text(s)
    stream = entries["client_stream_io"][0]
    with stream.open("a") as f:
        f.write("""
verus! {impl Stream {
    pub fn finished_flight(&self)->(f:Flight) requires self.view().input.len()==48,
        ensures f@==self.view().input,
    {let mut f=[0;48];f.copy_from_slice(&self.input);f}
}}
""")
    hub = entries["client_stream"][0]
    s = once(hub.read_text(),"pub attempt:Option<usize>,","pub attempt:Option<usize>,pub caps:(u32,u32),")
    s = once(s,"&& ds[a as int].nonce==v.nonce", "&& b.caps==(ds[a as int].accepted.max_request,ds[a as int].accepted.max_response)\n            && ds[a as int].nonce==v.nonce")
    s = once(s,"policy:policy::Policy<'p>,attempt:Option<usize>,","policy:policy::Policy<'p>,attempt:Option<usize>,caps:(u32,u32),")
    s = once(s,"attempt:self.attempt,offer:self.offer@", "attempt:self.attempt,caps:self.caps,offer:self.offer@")
    s = once(s,"checker,policy,attempt:None,", "checker,policy,attempt:None,caps:(0,0),")
    s = once(s,"self.attempt=match decision", """if let Admission::Enrolled(a)=decision {
                    proof {assert(clients.approvals()[a as int].valid::<C>());}
                    self.caps=(confined_boundary::offer::read_word(body,164),confined_boundary::offer::read_word(body,168));
                }
                self.attempt=match decision""")
    hub.write_text(s + (HERE/"socket_packets.rs.in").read_text())
    for name,deps in [("owned_application",list(entries))]:
        root=work/"application"
        root.mkdir()
        for file in (name+".rs","owned_records.rs","selected_producer.rs","application_steps.rs.in"):
            shutil.copyfile(HERE/file,root/file)
        entries[name]=(root/(name+".rs"),deps)
    return receipt,entries
