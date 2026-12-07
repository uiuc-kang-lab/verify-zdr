"""Propagate the backend call transition through the original scheduler operations."""
import re


def post(path, method, clauses):
    source = path.read_text()
    start = list(re.finditer(r"^    (?:pub )?fn " + method + r"\b", source, re.M))
    if len(start) != 1:
        raise ValueError(f"expected one {path.name}::{method}")
    pos = source.index("ensures ", start[0].end()) + len("ensures ")
    body = source.index("\n    {", start[0].end())
    if pos >= body:
        raise ValueError(f"missing contract {path.name}::{method}")
    path.write_text(source[:pos] + clauses + ",\n            " + source[pos:])


def install_contracts(entry):
    stream = entry.with_name("flight_stream.rs")
    pool = entry.with_name("first_read_pool.rs")
    sessions = entry.with_name("flight_sessions.rs")
    lane = entry.with_name("application_lane.rs")

    def published(var, result, ty, success):
        return f"""final({var}).ledger() == match {result} {{
                {ty}::Refused => old({var}).ledger(),
                {ty}::Silent(c) | {ty}::{success}(c,_) => old({var}).ledger().push(c),
            }},
            match {result} {{
                {ty}::Silent(c) | {ty}::{success}(c,_) => c.channel == CHANNEL,
                _ => true,
            }}"""

    def returned(var, result, channel):
        return f"""final({var}).ledger() == match {result} {{
                Some(r) => old({var}).ledger().push(r.call), None => old({var}).ledger(),
            }}, {result} matches Some(r) ==> r.call.channel == {channel}"""

    def app_delta(var):
        return f"""final({var}).ledger() == if final({var}).applications() == old({var}).applications() {{
                old({var}).ledger()
            }} else {{ old({var}).ledger().push(final({var}).applications().last().0) }},
            final({var}).applications() != old({var}).applications() ==>
                final({var}).applications().last().0.channel == final({var}).applications().last().1.channel_spec()"""

    for path, var, result, ty, success, ch in (
        (stream, "history", "result", "StartWrite", "Published", "schedule"),
        (pool, "self", "result", "StartWrite", "Published", "flight_stream::flight_history::query_driver"),
        (sessions, "self", "p", "Publication", "Started", "flight_stream::flight_history::query_driver"),
        (entry, "self", "out", "Publication", "Started", ""),
    ):
        first = (ch + "::" if ch else "") + "Input::InitiatorFirst"
        method = "initiate" if path == entry else "publish"
        post(path, method, published(var,result,ty,success).replace("CHANNEL",first))

    for path,var,result,method,ch in (
        (stream,"history","decision","dispatch","schedule::"),
        (pool,"self","decision","dispatch","flight_stream::flight_history::query_driver::"),
        (sessions,"self","d","dispatch","flight_stream::flight_history::query_driver::"),
        (entry,"self","out","respond",""),
    ):
        post(path, method, returned(var,result,ch+"Input::ResponderFlight"))

    for path, constructor, framed in (
        (pool, "pool", ("control","open","receive")),
        (sessions, "s", ("control","open","receive","send")),
        (entry, "s", ("setup","open_responder","read_first","write_first","first_flush")),
    ):
        # Scheduler also defines Book::new.
        if path == entry:
            from stage import replace
            replace(path,"ensures s.valid(), s.applications().len() == 0",
                    "ensures s.ledger().len() == 0, s.valid(), s.applications().len() == 0")
        else:
            post(path,"new",constructor+".ledger().len() == 0")
        for method in framed:
            post(path,method,"final(self).ledger() == old(self).ledger()")

    for path, var, methods in (
        (pool,"self",("application",)), (sessions,"self",("application",)),
        (lane,"sessions",("received","seal")), (entry,"sessions",("advance",)),
        (entry,"self",("step",)),
    ):
        for method in methods:
            post(path,method,app_delta(var))

    post(entry, "perform", """may_append(old(self).ledger(),final(self).ledger(),
                old(self).potential(&op))""")
