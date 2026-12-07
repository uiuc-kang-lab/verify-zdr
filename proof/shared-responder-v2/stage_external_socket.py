"""Connect the two issued application dispatchers to their owning external writer."""
import shutil
import check_socket_polls as parent

HERE = parent.HERE
RECEIPT = HERE / "socket-polls-evidence.json"
once = parent.stage.once


def post(text, method, clause):
    start = text.index(method)
    at = text.index("ensures ", start) + len("ensures ")
    return text[:at] + clause + ",\n            " + text[at:]


def stage(work):
    original = parent.graph.reg.receipt(RECEIPT, "79dc4f7e92d267ab79e7b9c308c86bf419b705e6ef8141080a4ab45817687bfb")
    _, entries = parent.prior.stage.stage(work)
    observed = work / "observed"
    observed.mkdir()
    parent.stage.install(entries, observed, parent.ARTICLE)
    for name, digest in original["staged_trees_sha256"].items():
        if parent.prior.sources.source_tree(entries[name][0].parent) != digest:
            raise ValueError("different poll-observed application " + name)
    attach(entries)
    return original, entries


def attach(entries):
    positive = """t matches Transfer::Progress(k) ==> (old(self).writer().state()==WriteStatus::Pending
                && 0<k<=old(self).writer().limit()-old(self).writer().cursor()) ==> ({
                &&& b.len()==t->Progress_0 && final(self).writer().cursor()==old(self).writer().cursor()+t->Progress_0
                &&& final(self).writer().state()==if final(self).writer().cursor()==final(self).writer().wire().len(){WriteStatus::Complete}else{WriteStatus::Pending}
            })"""
    p = entries["issued_outputs"][0]
    src = post(p.read_text(), "pub fn advance(&mut self,t:", positive)
    src = once(src, "p.material()==m,p.valid(),p.writer().cursor()==0", "p.material()==m,p.valid(),p.writer().state()==WriteStatus::Pending,p.writer().cursor()==0")
    src = once(src, "Self::External(p)=>p.valid() && p.writer().cursor()==0", "Self::External(p)=>p.valid() && p.writer().state()==WriteStatus::Pending && p.writer().cursor()==0")
    p.write_text(src)
    p = entries["run_custody"][0].with_name("run_route.rs.in")
    src = post(p.read_text(), "pub fn advance(&mut self,t:", positive.replace("Transfer::","issued_frame::Transfer::").replace("WriteStatus::","issued_frame::WriteStatus::"))
    src = once(src, "    pub fn pending(&self)", """    pub proof fn frame_form(&self)
        requires self.valid(),
        ensures self.writer().wire()==issued_frame::frame(self.material().second@),
    {}
    pub fn pending(&self)""")
    src = once(src, "w.id()==id && w.writer().cursor()==0", "w.id()==id && w.writer().cursor()==0 && w.writer().state()==issued_frame::WriteStatus::Pending")
    p.write_text(src)
    p = entries["approved_first"][0]
    s = p.read_text()
    raw_prefix = "old(self).raw().is_prefix_of(final(self).raw())"
    for method in ("pub fn issue(", "pub fn forward("):
        s = post(s, method, raw_prefix)
    s = once(s, "out.1 matches Some(w) ==> w.valid() && w.provenance() && w.source()==final(self).raw(),", """out.1.is_some()==(out.0 matches Some((Answer::External(_),_))),
            out.1 matches Some(w) ==> w.valid() && w.provenance() && w.source()==final(self).raw()
                && w.id()==id && p==Payload::Peer(w.first()) && out.0==Some((Answer::External(w.material().second),Owner::Missing))
                && w.writer().cursor()==0 && w.writer().state()==application_frame::WriteStatus::Pending,""")
    p.write_text(s)
    p = entries["client_stream"][0]
    s = p.read_text()
    s = post(s, "fn drive<G:", "old(clients).raw().is_prefix_of(final(clients).raw())")
    hub_prefix = "old(self).clients().raw().is_prefix_of(final(self).clients().raw())"
    for method in ("pub fn issue(", "pub fn drive(", "pub fn packet("):
        s = post(s, method, hub_prefix)
    start = s.index("    pub fn responder(")
    end = s.index("\n    }", s.index("let reply=self.clients.forward", start)) + 6
    existing = s[start:end]
    legacy = existing[:existing.index("        let reply=")] + "        self.responder_flight(ctx,first).0\n    }"
    routed = once(existing, "pub fn responder(", "pub fn responder_flight(")
    routed = once(routed, "->(out:Option<Answer>)", "->(out:(Option<Answer>,Option<run_custody::Writing<R>>))")
    routed = post(routed, "pub fn responder_flight", hub_prefix + ", out.0.is_none() ==> final(self).clients().log()==old(self).clients().log()")
    routed = once(routed, "out matches Some(a) ==>", """out.1.is_some()==(out.0 matches Some(Answer::External(_))),
            out.1 matches Some(w) ==> w.valid() && w.provenance() && w.id()==ctx && w.first()==first
                && w.source()==final(self).clients().raw() && out.0==Some(Answer::External(w.material().second))
                && w.writer().cursor()==0 && w.writer().state()==application_frame::WriteStatus::Pending,
            out.0 matches Some(a) ==>""")
    routed = once(routed, "let reply=self.clients.forward(ctx,Payload::Peer(first),None).0;", "let (reply,w)=self.clients.forward(ctx,Payload::Peer(first),None);")
    routed = once(routed, "match reply {Some((a,_))=>Some(a),None=>None}", "(match reply {Some((a,_))=>Some(a),None=>None},w)")
    p.write_text(s[:start]+legacy+"\n"+routed+s[end:])
    for name in ("owned_application", parent.prior.stage.APP):
        extend_application(entries[name][0])


def extend_application(root):
    for name in ("external_flights.rs","external_socket.rs.in"):
        shutil.copyfile(HERE / name, root.with_name(name))
    s = once(root.read_text(), "pub mod owned_records;", """pub mod owned_records;
pub mod external_flights;
use external_flights::{Flights,Phase as FlightPhase};""")
    s = once(s, "hub:Sockets<'p,C,G,R>,seats:Vec<", "external:Flights<R>,hub:Sockets<'p,C,G,R>,seats:Vec<")
    root.write_text(s + '\ninclude!("external_socket.rs.in");\n')
    p = root.with_name("application_steps.rs.in")
    s = p.read_text()
    s = once(s, "&&& self.hub().valid() && self.handler()", "&&& self.flights().valid(self.raw())\n        &&& self.hub().valid() && self.handler()")
    s = once(s, "requires old_state.valid(),", "requires old_state.valid(),self.external==old_state.external,old_state.raw().is_prefix_of(self.raw()),")
    s = once(s, "ensures forall|i:int| 0<=i<self.seats().len() && skip", "ensures self.external.valid(self.raw()),forall|i:int| 0<=i<self.seats().len() && skip")
    s = once(s, "        assert forall|i:int| 0<=i<self.seats().len() && skip", "        self.external.extend(old_state.raw(),self.raw());\n        assert forall|i:int| 0<=i<self.seats().len() && skip")
    s = once(s, "requires self.hub().valid(),self.handler().ready()", "requires self.external.valid(self.raw()),self.hub().valid(),self.handler().ready()")
    for method in ("open", "io", "drive", "issue", "submit", "respond", "progress", "returned", "complete"):
        s = post(s, "pub fn " + method + "(", "final(self).flights()==old(self).flights()")
    for method in ("client_receive", "server_receive"):
        s = post(s, "fn " + method + "(", "final(self).flights()==old(self).flights()")
    s = once(s,"hub:Sockets::new(game,route,epochs,attempts)", "external:Flights::new(),hub:Sockets::new(game,route,epochs,attempts)")
    start=s.index("    pub fn peer("); stop=s.index("    pub fn submit(",start)
    peer=s[start:stop]
    for method in ("second_bytes", "second_return"):
        peer = post(peer, "pub fn " + method + "(", """final(self).flights().ids()==old(self).flights().ids(),
            forall|k:int| 0<=k<old(self).flights().all().len() && old(self).flights().ids()[k]!=ctx
                ==> #[trigger] final(self).flights().all()[k]==old(self).flights().all()[k]""")
    peer=post(peer,"pub fn peer(", """old(self).flights().all().is_prefix_of(final(self).flights().all()),
            (final(self).flights().all().len()!=old(self).flights().all().len()) ==>
                out==Outcome::Published && (final(self).flights().at(ctx) matches Some(f) && f.phase()==FlightPhase::Header
                && f.origin().source()==final(self).raw() && f.origin().first()==first && f.origin().id()==ctx),
            (old(self).flights().at(ctx).is_none() && old(self).log().len()<final(self).log().len()
                && final(self).log().last().2 is External) ==> final(self).flights().all().len()==old(self).flights().all().len()+1""")
    peer=once(peer,"let a=self.hub.responder(ctx,first);","""if self.external.index(ctx).is_some(){return Outcome::Waiting;}
        let (a,w)=self.hub.responder_flight(ctx,first);""")
    peer=once(peer,"        match a {","""        if let Some(writer)=w {
            self.external.attach(ctx,writer,Ghost(self.hub.clients().raw()));
            proof{self.establish();}
            return Outcome::Published;
        }
        match a {""")
    peer=post(peer,"pub fn second_bytes(", """(old(self).flights().at(ctx) matches Some(f)) ==> ({
                let f=old(self).flights().at(ctx).unwrap();let t=final(self).flights().at(ctx).unwrap();
                &&& t.origin()==f.origin() && t.phase()==f.phase() && t.offset() as int==f.offset() as int+out.len()
                &&& out.len()==if n<=f.limit()-f.offset(){n as int}else{0int}
                &&& out@==f.wire().subrange(f.offset() as int,t.offset() as int)
            })""")
    peer=once(peer,"        let mut bytes=Vec::new();","""        if let Some(i)=self.external.index(ctx){
            let bytes=self.external.edit(i).bytes(n);
            proof{self.external.kept(&old(self).external,self.raw(),i);}
            return bytes;
        }
        let mut bytes=Vec::new();""")
    peer=post(peer,"pub fn second_return(", """(old(self).flights().at(ctx) matches Some(f)) ==> ({
                let f=old(self).flights().at(ctx).unwrap();let t=final(self).flights().at(ctx).unwrap();
                &&& t.origin()==f.origin() && t.offset()==f.offset()
                &&& applied==(matches!(f.phase(),FlightPhase::Header|FlightPhase::Body|FlightPhase::Flush)
                    && (!ok || f.offset()==f.limit()))
                &&& t.phase()==if !applied{f.phase()}else if !ok{FlightPhase::Failed}else{
                    match f.phase(){FlightPhase::Header=>FlightPhase::Body,FlightPhase::Body=>FlightPhase::Flush,_=>FlightPhase::Flushed}}
            })""")
    peer=once(peer,"        let Some(i)=self.server(ctx) else{return false;};","""        if let Some(i)=self.external.index(ctx){
            let result=self.external.edit(i).returned(ok);
            proof{self.external.kept(&old(self).external,self.raw(),i);}
            return result;
        }
        let Some(i)=self.server(ctx) else{return false;};""")
    p.write_text(s[:start]+peer+s[stop:])
    p=root.with_name("application_input_steps.rs.in")
    s=once(p.read_text(),"requires prior.valid(),self.seats()==prior.seats()", "requires self.external==prior.external,prior.valid(),self.seats()==prior.seats()")
    for method in ("dispatch_read", "input"):
        s = post(s, "pub fn " + method + "(", "final(self).flights()==old(self).flights()")
    p.write_text(s)
