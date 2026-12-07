"""Attach a protected enrollment roster to each of the two application dispatchers."""
import re

import check_registered_submission as prior

previous = prior.stage
HERE = previous.HERE
RECEIPT = HERE / "registered-submission-evidence.json"
REGISTRY = HERE / "protected_enrollment.rs.in"
once = previous.once
sockets = previous.sockets


def add(path, anchor, addition):
    path.write_text(once(path.read_text(), anchor, addition + "\n" + anchor))


# Forward the ordinary socket calls with their verified contracts. Issuance and
# handoff are implemented by the registry itself, which keeps sole custody of both.
def public_ports(app):
    files = {
        "application_steps.rs.in": ("open", "io", "drive", "phase", "peer", "second_bytes", "second_return",
                                    "submit", "respond", "progress", "returned", "complete"),
        "application_input_steps.rs.in": ("input", "dispatch_read", "read_status"),
    }
    methods = []
    for filename, names in files.items():
        source = app.with_name(filename).read_text()
        for name in names:
            start = source.index("    pub fn " + name + "(")
            end = source.index("\n    {", start)
            signature, contract = source[start:end].split("\n", 1)
            params = signature[signature.index("self,") + 5:signature.index(")->")]
            args = [param.split(":", 1)[0] for param in params.split(",")]
            if not all(arg.isidentifier() for arg in args) or "Self::" in contract:
                raise ValueError("changed public socket signature or contract " + name)
            contract = contract.replace("R::Provider", "V")
            if "&mut self" in signature:
                contract = re.sub(r"\*?(old|final)\(self\)", r"\1(self).application()", contract)
                contract = once(contract, "requires ", "requires old(self).coherent(),")
                contract = once(contract, "ensures ", """ensures final(self).coherent(),final(self).rows()==old(self).rows(),
            final(self).members()==old(self).members(),final(self).serial()==old(self).serial(),""")
            else:
                contract = contract.replace("self.", "self.application().")
            methods.append(signature + "\n" + contract + "\n    {self.app." + name + "(" + ",".join(args) + ")}")
    return "\n\n".join(methods)


def stage(work):
    receipt = sockets.graph.reg.receipt(RECEIPT, "6a92f3eecd3fd9a7a955f7df2964ad71654d9989d319cc55d5490baed5445ef6")
    _, entries = previous.stage(work)
    for name, digest in receipt["staged_trees_sha256"].items():
        if prior.prior.sources.source_tree(entries[name][0].parent) != digest:
            raise ValueError("different registered-submission source " + name)
    boundary = entries["confined_boundary"][0].with_name("effects.rs")
    add(boundary, "pub fn packet_grant<", """
impl Roster {
    pub fn member(&self,id:usize)->(member:bool)
        ensures member==(id<self.list().len() && self.list()[id as int]),
    { id<self.members.len() && self.members[id] }
}
impl<C:nk::Primitives,H:Handler> Ready<C,H> {
    pub fn socket_owner(&self,session:&Session,first:&[u8;48],second:&[u8;48])->(out:Option<Label>)
        ensures out==if !self.consumed() && self.channel().session()==*session
            && self.channel().transcript()==seq![first@,second@] {Some(self.who())} else {None},
    {
        let (s,f,g)=self.transport.owner_link();
        if self.used || !crate::same_digest(&s.key,&session.key) || !crate::same_digest(&s.binding,&session.binding)
            || !crate::policy::same_bytes(&f,first) || !crate::policy::same_bytes(&g,second) {return None;}
        assert(s.key =~= session.key && s.binding =~= session.binding);
        assert(seq![f@,g@] =~= seq![first@,second@]);
        Some(self.label)
    }
}""")
    add(entries["issued_outputs"][0], "impl Pending {", """
impl Pending {
    pub fn flights(&self)->(f:([u8;48],[u8;48]))
        ensures f==(self.material().first,self.material().second),
    {(self.material.first,self.material.second)}
}""")
    add(entries["external_continuation"][0], "    pub fn number(&self)", """
    pub fn public_session(&self)->(s:&Session) ensures *s==self.session(), {&self.session}
""")
    add(entries["public_external"][0], "    pub fn into_epoch(self)", """
    pub fn issued_ref(&self)->(x:&IssuedEpoch) ensures *x==self.epoch(), {&self.epoch}
""")
    root = entries["run_custody"][0]
    with root.open("a") as f:
        f.write("""
#[cfg(verus_keep_ghost)] use confined_boundary::composition::Transport as _;
use confined_boundary::{composition::Handler as WorkerHandler,effects::measured_prelude::owned::Ready as Worker,noise_nk as nk};
verus! {
impl<'m,'w,P:server::Primitives,D:Digest> Writing<Profile<'m,'w,P,D>> {
    pub fn registered_owner<K:nk::Primitives,F:WorkerHandler>(&self,worker:&Worker<K,F>)->(out:Option<Label>)
        ensures out==match self.epoch() {
            Some(e) if !worker.consumed() && worker.channel().session()==Profile::<P,D>::issued(e).session()
                && worker.channel().transcript()==seq![self.material().first@,self.material().second@]=>Some(worker.who()),
            _=>None,
        },
    {
        let issued=match self.epoch.as_ref()? { Prepared::Standard(x)=>x,Prepared::WithModel(m)=>m.issued_ref() };
        let (first,second)=self.pending.flights();
        worker.socket_owner(issued.public_session(),&first,&second)
    }
}
}
""")
    for name in ("owned_application", prior.prior.stage.APP):
        app = entries[name][0]
        add(app.with_name("external_flights.rs"), "    pub fn status(&self)", """
    pub fn flushed(&self)->(w:Option<&Writing<R>>)
        requires self.sound(),
        ensures w.is_some()==(self.phase()==Phase::Flushed),
            w matches Some(v) ==> v.epoch()==self.origin().epoch() && v.material()==self.origin().material(),
    {if matches!(self.phase,Phase::Flushed){self.pending.as_ref()}else{None}}
""")
        steps = app.with_name("application_steps.rs.in")
        steps.write_text(sockets.stage.post(steps.read_text(), "pub fn issue(", """match r {
            None=>final(self).log()==old(self).log(),Some((ctx,a))=>final(self).log()==old(self).log().push((
                Call{channel:Input::Context,context:ctx,session:0},Payload::Issue(wire_origin::cursor(old(self).log()),nonce),a))
        }"""))
        app.with_name(REGISTRY.name).write_text(once(REGISTRY.read_text(), "    /* PUBLIC_SOCKET_METHODS */", public_ports(app)))
        with app.open("a") as f:
            f.write('\ninclude!("protected_enrollment.rs.in");\n')
    return receipt, entries
