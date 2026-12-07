"""Strengthen the frozen packet scheduler's contracts without changing any original body."""
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
PARENT = "proof/overlapping-packet-arbiter/evidence.json"
PIN = "761c237ddfd962349e686110bb53b0b51a19ed8897982ac417f19d4240de9792"


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def check_pin(path, expected):
    if digest(path) != expected:
        raise ValueError(f"source mismatch: {path}")


def post(path, method, clauses, anchor=None):
    text = path.read_text()
    pattern = r"^    (?:pub )?fn " + method + r"\b"
    hits = [m.start() for m in re.finditer(pattern, text, re.M)
            if anchor is None or text[m.start():].startswith(anchor)]
    if len(hits) != 1:
        raise ValueError(f"ambiguous {path.name}::{method}")
    start = hits[0]
    offset = text.index("    {", start)
    pos = text.find("ensures ", start, offset)
    if pos == -1:
        pos = offset
        inserted = "    ensures " + clauses + ",\n"
    else:
        pos += len("ensures ")
        inserted = clauses + ",\n            "
    path.write_text(text[:pos] + inserted + text[pos:])


def stage(root, work, keep_original=False):
    root = root.resolve()
    check_pin(root / PARENT, PIN)
    d = json.loads((root / PARENT).read_bytes())
    for path, pin in d["inputs_sha256"].items():
        check_pin(root / path, pin)
    spec = importlib.util.spec_from_file_location("parent_arbiter", root / "proof/overlapping-packet-arbiter/build.py")
    parent = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(parent)
    entry = parent.stage(work,root)
    for path,pin in d["staged_sha256"].items():
        check_pin(entry.with_name(path),pin)
    original = {n:entry.with_name(n).read_text() for n in d["staged_sha256"]}
    lane = entry.with_name("application_lane.rs")
    sessions = entry.with_name("flight_sessions.rs")
    for name in ("write","flush","read","receipt_decision","received","received_entered","seal","seal_entered"):
        post(lane,name,"old(self).stage()==Stage::Closed ==> final(self).stage()==Stage::Closed")
    for name in ("publish","publish_entered"):
        post(sessions,name,"p matches Publication::Silent(c) ==> c.session==attempt")
    for name in ("setup","initiate","initiate_entered","write_first","first_flush","open_responder","read_first",
                 "respond","respond_entered","step","step_entered","perform_observed","perform_observed_entered"):
        anchor = "    pub fn respond" + ("_entered" if name.endswith("_entered") else "") + "(&mut self,id" if name.startswith("respond") else None
        post(entry,name,"final(self).absorbs(old(self))",anchor)

    post(entry,"read_first","""old(self).waiting_flight(Side::Server,id) && event is Stopped ==> final(self).terminal(Side::Server,id),
            old(self).waiting_flight(Side::Server,id) && event is Interrupted ==> final(self).waiting_flight(Side::Server,id)""")
    post(entry,"next_read","""(side==Side::Client && self.position(side,id)==Position::Application(Stage::Reading(application_frame::Phase::SecondFlight))
            || side==Side::Server && self.position(side,id)==Position::FirstRead)
            ==> (size.is_some()==self.waiting_flight(side,id))""")

    lane_read = """old(book).lane(id) matches Some(l) && l.stage()==Stage::Reading(application_frame::Phase::SecondFlight)
        && (l.read_cut() matches Some(ReadStatus::Need(_))) ==> {
            &&& event matches Event::Read(Transfer::Stopped) ==> terminal_position(final(book).view(id))
            &&& (event matches Event::Read(Transfer::Interrupted)) || event is Dispatch ==>
                final(book).lane(id)==old(book).lane(id) && final(sessions).ledger()==old(sessions).ledger()
        }"""
    for name in ("advance","advance_entered"):
        post(entry,name,"""terminal_position(old(book).view(id)) ==> terminal_position(final(book).view(id))
            && old(sessions).ledger()==final(sessions).ledger(), """ + lane_read,
             "    fn " + name + "(book:")
    for name in ("step","step_entered"):
        post(entry,name,"""old(self).waiting_flight(Side::Client,id) && side==Side::Client
            ==> ((event matches Event::Read(Transfer::Stopped) ==> final(self).terminal(side,id))
            && (((event matches Event::Read(Transfer::Interrupted)) || event is Dispatch)
                 ==> final(self).waiting_flight(side,id) && final(self).ledger()==old(self).ledger()))""")
    for name in ("respond","respond_entered"):
        anchor = "    pub fn " + name + "(&mut self,id"
        post(entry,name,"old(self).waiting_flight(Side::Server,id) ==> out.is_none() && final(self).waiting_flight(Side::Server,id)",anchor)
    for name in ("perform_observed","perform_observed_entered"):
        post(entry,name,"final(self).handshake_operation(old(self),op)")
    post(entry,"tick","""final(self).machine().absorbs(&old(self).machine()),
            out.is_some() ==> final(self).machine().handshake_operation(&old(self).machine(),op)""")
    post(entry,"execute","""final(self).quota().machine().absorbs(&old(self).quota().machine()),
            ready.step().answer.is_some() ==> final(self).quota().machine().handshake_operation(&old(self).quota().machine(),job.op())""")
    with entry.open("a") as out:
        out.write("\n" + (HERE / "isolation.rs").read_text())
    return (entry,original) if keep_original else entry
