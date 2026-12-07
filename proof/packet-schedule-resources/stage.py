"""Extend the pinned scheduler at its three backend calls with seven public resource counters."""
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
DEFAULT_ROOT = HERE.parents[1]
PARENT = "application_call_budget_evidence.json"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require_hash(path, expected):
    if digest(path) != expected:
        raise ValueError(f"changed input {path}")


def replace(path, before, after):
    source = path.read_text()
    if source.count(before) != 1:
        raise ValueError(f"ambiguous or missing source hook in {path.name}: {before!r}")
    path.write_text(source.replace(before, after))


def append(path, code):
    with path.open("a") as stream:
        stream.write("\n" + code)


def stage(work, root=DEFAULT_ROOT):
    prior_dir = root / "proof/noise-packets"
    sys.path.insert(0, str(prior_dir))
    from check_application_call_budget import stage as parent_stage
    prior = prior_dir / PARENT
    require_hash(prior, PARENT_SHA)
    receipt = json.loads(prior.read_bytes())
    for name in ("check_application_call_budget.py", "application_call_budget.rs", "application_budget_schedule.rs"):
        require_hash(prior_dir / name, receipt["input_sha256"][name])
    entry = parent_stage(work)
    for name, expected in receipt["staged_sha256"].items():
        require_hash(entry.with_name(name), expected)

    history = entry.with_name("flight_history.rs")
    replace(history, "    driver: Driver,", "    driver: Driver,\n    meter: Meter,")
    replace(history, "Self { driver: Driver::new", "Self { meter: Meter::empty(), driver: Driver::new")
    replace(history, "&&& self.driver.valid()", """&&& self.driver.valid()
        &&& self.meter.exact()
        &&& forall|ch:Input| #[trigger] self.meter.count(ch) <= self.driver.queries(ch)""")
    replace(history, "ensures s.valid(), s.applications() == game.applications()", "ensures s.ledger().len() == 0, s.valid(), s.applications() == game.applications()")
    replace(history, "!(action matches Action::Forward(call)", "final(self).ledger() == old(self).ledger(),\n            !(action matches Action::Forward(call)")
    replace(history, "(result is Refused) == !old(self).permitted", """final(self).ledger() == match result {
                FirstResult::Refused => old(self).ledger(),
                FirstResult::Silent(c) | FirstResult::Published(c,_) => old(self).ledger().push(c),
            },
            (result is Refused) == !old(self).permitted""")
    replace(history, "decision.is_some() == old(self).permitted", """final(self).ledger() == match decision {
                Some(r) => old(self).ledger().push(r.call), None => old(self).ledger(),
            },
            decision.is_some() == old(self).permitted""")
    replace(history, "exact_transition(old(self).applications(),", """final(self).ledger() == match result {
                Some(r) => old(self).ledger().push(r.call), None => old(self).ledger(),
            },
            exact_transition(old(self).applications(),""")
    for callsite in ("let Some(flight) = self.game.first(call)", "let reply = self.game.respond(call, peer);",
                     "let output = self.game.apply(call, input);"):
        replace(history, "        " + callsite, """        proof {
            self.driver.channel_cap(call.channel);
            self.driver.representable_limits();
        }
        self.meter.record(call);
        """ + callsite)
    append(history, (HERE / "meter.rs").read_text())

    append(entry.with_name("query_driver.rs"), """verus! {
impl Driver {
    pub proof fn representable_limits(&self)
        ensures self.epoch_limit() <= usize::MAX, self.attempt_limit() <= usize::MAX,
    {}
}
}""")
    for file, impl, owner, module, args in (
        ("first_read_pool.rs", "impl<G: HandshakeOracle,P: PublicProjection> ReadPool<G,P>",
         "history", "flight_stream::flight_history", "self.epoch_limit(),self.attempt_limit()"),
        ("flight_sessions.rs", "impl<G: HandshakeOracle,P: PublicProjection> Sessions<G,P>",
         "readers", "flight_stream::flight_history", "self.epoch_limit(),self.limit()"),
        (entry.name, "impl<G: TrafficOracle,P: PublicProjection,H: Digest> Scheduler<G,P,H> where G::Reply: SecondReply",
         "sessions", "first::flight_history", "self.capacity(Side::Server),self.capacity(Side::Client)"),
    ):
        append(entry.with_name(file), f"""verus! {{
{impl} {{
    pub closed spec fn ledger(&self) -> Seq<{module}::query_driver::Call> {{ self.{owner}.ledger() }}
    pub proof fn check_meter(&self,ch:{module}::query_driver::Input)
        requires self.valid(),
        ensures {module}::query_driver::calls(self.ledger(),ch) <= {module}::query_driver::cap(ch,{args}),
    {{ self.{owner}.check_meter(ch); }}
    pub fn meter(&self) -> (m: &{module}::Meter)
        requires self.valid(),
        ensures m.history() == self.ledger(), m.exact(), forall|ch: {module}::query_driver::Input| #[trigger] m.count(ch)
            <= {module}::query_driver::cap(ch,{args}),
    {{ self.{owner}.meter() }}
}}
}}""")
    from contracts import install_contracts
    install_contracts(entry)
    append(entry, (HERE / "quota.rs").read_text())
    # Re-check the exact arithmetic used by failure_mass. Remove the unused secrecy
    # import and subsequent secrecy-only lemmas to keep this crate self-contained.
    from evaluate import predecessor
    predecessor(root)
    math = (root / "proof/ideal-attestation/packet_advantage_arithmetic.rs").read_text()
    prefix, boundary, _ = math.partition("pub proof fn orientation(")
    if not boundary or prefix.count("use confined_boundary::receipt_channel_hybrid::guess;") != 1:
        raise ValueError("changed packet arithmetic boundary")
    append(entry, prefix.replace("use confined_boundary::receipt_channel_hybrid::guess;", "") + "\n}\n}\n")
    auth = (root / "proof/packet-authentication-cost/tickets.rs").read_text()
    prefix, boundary, _ = auth.partition("// Both predicates live on one law.")
    if not boundary or prefix.count("pub proof fn failure_mass(") != 1:
        raise ValueError("changed authentication arithmetic boundary")
    append(entry, prefix + "\n}\n}\n")
    append(entry, (HERE / "probability.rs").read_text())
    return entry


PARENT_SHA = "7720de6c19ffc125015075e26eb3da84c745f0901dce245f25f53c12c03f370f"
