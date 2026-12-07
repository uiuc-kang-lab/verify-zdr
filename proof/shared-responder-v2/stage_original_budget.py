"""Charge every original scheduler port invocation to its actual single-use driver slot."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
BUDGET = HERE.parent / "noise-packets/application_call_budget.rs"
INPUTS = ("stage_original_budget.py", "no_original_receive.rs.in", "original_ledger_budget.rs.in")
DELTAS = {"application_scheduler": 9, "authenticated_receipt_route": 0}


def replace(path, anchor, text):
    code = path.read_text()
    if code.count(anchor) != 1:
        raise ValueError("different original application port near " + anchor)
    path.write_text(code.replace(anchor, text))


def append(path, code):
    with path.open("a") as out:
        out.write("\n" + code + "\n")


def legacy(root, budget=BUDGET):
    directory = root.parent
    history = directory / "flight_history.rs"
    anchor = "&&& self.driver.valid()"
    replace(history, anchor, anchor + "\n        &&& charged(self.driver,self.applications())")
    anchor = "        Some(AppResult { call, output })"
    replace(history, anchor, "        proof {charge_submission(old(self).driver,self.driver,old(self).applications(),call,input,output);}\n" + anchor)
    append(history, budget.read_text())
    append(history, (HERE / "no_original_receive.rs.in").read_text())
    for filename, ty, field, owner in (
        ("first_read_pool", "ReadPool", "history", "application_budget"),
        ("flight_sessions", "Sessions", "readers", "single_receive"),
    ):
        append(directory / (filename + ".rs"), f"""verus! {{
impl<G:HandshakeOracle,P:PublicProjection> {ty}<G,P> {{
    pub proof fn single_receive(&self,id:usize)
        requires self.valid(),
        ensures flight_stream::flight_history::on_port(self.applications(),Input::InitiatorReceive,Some(id))<=1,
    {{self.{field}.{owner}(id);}}
}}
}}""")
    append(directory / "private_ports/ideal_port_events.rs", (HERE / "original_ledger_budget.rs.in").read_text())

def route(root):
    # This is the return of the original addressed finish. The equality and
    # the earlier history are the scheduler's own observation from the preceding milestone.
    anchor = "                &&& event.2==application_scheduler::flight_sessions::Out::Receipt(returned)"
    replace(root, anchor, anchor + """
                &&& prior.applications()==old(ledger).base().view().machine().applications()
                &&& next.applications()==final(ledger).base().view().machine().applications()
                &&& application_scheduler::flight_sessions::first_read_pool::flight_stream::flight_history::no_receive(
                    prior.applications(),self.grant().address().0)
""")
    anchor = "                assert(b.at(s).response_ready());"
    replace(root, anchor, anchor + """
                old(ledger).client_receive_bound(s,self.grant().address().0);
                ledger.client_receive_bound(s,self.grant().address().0);
                assert(a.at(s).applications().drop_last() =~= b.at(s).applications());
""")
