"""Keep the original admitted attempt's context through the genuine receipt installation."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
INPUTS = ("stage_registered_receipt_origin.py", "finish_registered_receipt.rs.in")
DELTAS = {"application_scheduler": 1, "mixed_receipt": 0, "authenticated_receipt_route": 1}


def change(text, old, new, count=1):
    if text.count(old) != count:
        raise ValueError(f"expected {count} registered-receipt anchors for {old!r}")
    return text.replace(old, new)


def legacy(root):
    root = Path(root)
    driver = root / "query_driver.rs"
    s = driver.read_text()
    # Phase changes keep every slot's enrolled owner. Registration is outside this transition.
    s = change(s, "    spec fn ok(&self)->bool", """    spec fn owners(&self)->Seq<usize> {
        Seq::new(self.slots@.len(), |i:int| self.slots@[i].owner)
    }
    spec fn ok(&self)->bool""")
    s = change(s, "ensures final(self).ok(),\n            final(self).slots@==old(self).slots@.update",
                  "ensures final(self).ok(),final(self).owners()==old(self).owners(),\n            final(self).slots@==old(self).slots@.update")
    s = change(s, "        if matches!(phase,Phase::Pending) {self.log=Ghost",
                  "        assert(self.owners() =~= old(self).owners());\n        if matches!(phase,Phase::Pending) {self.log=Ghost")
    s = change(s, "    pub closed spec fn epochs(&self)", "    pub closed spec fn owner_table(&self)->Seq<usize>{self.attempts.owners()}\n    pub closed spec fn epochs(&self)")
    for method in ("fn ask(", "fn feedback("):
        start = s.index(method)
        s = s[:start] + s[start:].replace("ensures final(self).valid(),", "ensures final(self).owner_table()==old(self).owner_table(),final(self).valid(),", 1)
    s = change(s, "            final(self).attempt_limit()==old(self).attempt_limit(), final(self).epoch_limit()==old(self).epoch_limit(),",
                  """            (cmd is Ask || cmd is Feedback) ==> final(self).owner_table()==old(self).owner_table(),
            result matches Action::Forward(c) ==> (c.channel==Input::InitiatorReceive ==>
                c.session<old(self).owner_table().len() && c.context==old(self).owner_table()[c.session as int]),
            final(self).attempt_limit()==old(self).attempt_limit(), final(self).epoch_limit()==old(self).epoch_limit(),""")
    s = change(s, "ensures owner matches Some(c) ==> c==self.label(Input::InitiatorSend,attempt).context,",
                  "ensures owner matches Some(c) ==> c==self.label(Input::InitiatorSend,attempt).context\n            && attempt<self.owner_table().len() && self.owner_table()[attempt as int]==c,")
    driver.write_text(s)
    for file, member in (("flight_history.rs", "driver"), ("first_read_pool.rs", "history"), ("flight_sessions.rs", "readers")):
        p = root / file
        s = change(p.read_text(), "    pub closed spec fn application_label(", f"    pub closed spec fn owner_table(&self)->Seq<usize>{{self.{member}.owner_table()}}\n    pub closed spec fn application_label(")
        s = change(s, "            (result matches Some(r) ==> final(self).application_phase", """            final(self).owner_table()==old(self).owner_table(),
            result matches Some(r) ==> (r.call.channel==Input::InitiatorReceive ==>
                r.call.session<old(self).owner_table().len() && r.call.context==old(self).owner_table()[r.call.session as int]),
            (result matches Some(r) ==> final(self).application_phase""")
        s = change(s, "ensures owner matches Some(c) ==> c==self.application_label(Input::InitiatorSend,attempt).context,", """ensures owner matches Some(c) ==> c==self.application_label(Input::InitiatorSend,attempt).context
            && attempt<self.owner_table().len() && self.owner_table()[attempt as int]==c,""")
        p.write_text(s)
    p = root / "application_lane.rs"
    s = change(p.read_text(), "    &&& after.valid() && after.outputs() == before.outputs()", "    &&& after.owner_table()==before.owner_table()\n    &&& after.valid() && after.outputs() == before.outputs()")
    s = change(s, "                            &&& input matches In::ReceiveResponse(v) && v@ == body",
               "                            &&& call.context==old(sessions).owner_table()[old(self).id() as int]\n                            &&& input matches In::ReceiveResponse(v) && v@ == body")
    p.write_text(s)
    p = root / "application_scheduler.rs"
    s = change(p.read_text(), "        self.origin_valid() && (!self.released",
               """        self.attempt<self.owner.inner.sessions.owner_table().len()
        && self.owner.inner.sessions.owner_table()[self.attempt as int]==self.service.id()
        && self.origin_valid() && (!self.released""")
    s = change(s, "->bool {prior.applications().is_prefix_of(self.applications())}",
               """->bool {
        prior.applications().is_prefix_of(self.applications()) && self.owner_table()==prior.owner_table()
    }""")
    s = change(s, "    pub closed spec fn protected_context(", "    pub closed spec fn owner_table(&self)->Seq<usize>{self.sessions.owner_table()}\n    pub closed spec fn protected_context(")
    for ref in ("old(self)", "prior"):
        old = "&&& row.0.channel==Input::InitiatorReceive && row.0.session==" + ref + ".attempt_id()"
        s = change(s, old, old + "\n                &&& row.0.context==" + ref + ".endpoint().id()")
    p.write_text(s)
    p = root / "private_ports/ideal_port_events.rs"
    s = change(p.read_text(), "    /// Read public Noise parameters from the protected live receiver", """    /// Test the existing service capability against the current live ledger row.
    pub fn owns_receipt(&self,service:&ServicePort<'brand>)->(r:bool)
        requires self.valid(),
        ensures r==self.base().matches(service.binding()),
            r ==> ({
                let g=service.binding();let row=self.base().view().at(g.seat());
                &&& (row.attempt_id(),row.endpoint().id())==g.address()
            }),
    {
        let ok=self.inner.accepts(&service.grant);
        proof {
            if ok {
                let k=service.grant.seat();
                assert(SharedConversations::fits(self.inner.store.entries()[k as int],self.inner.store.machine()));
            }
        }
        ok
    }

    /// Read public Noise parameters from the protected live receiver""")
    p.write_text(s)


def mixed(root):
    p = Path(root) / "receipt_origin.rs"
    s = change(p.read_text(), "&& o.framed()", "&& o.framed() && o.query_context()==o.endpoint().1")
    p.write_text(s)


def route(root):
    p = Path(root) / "authenticated_receipt_route.rs"
    p.write_text(p.read_text() + "\n" + (HERE / "finish_registered_receipt.rs.in").read_text())
