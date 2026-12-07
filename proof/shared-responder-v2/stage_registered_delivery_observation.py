"""Verify the actual registered reader and addressed transport against the issued-game cuts."""
from pathlib import Path
import re
import shutil

import check_issued_delivery_cut as predecessor

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "registered_delivery_observation.rs"
CRATE = "registered_delivery_observation"
INPUTS = (Path(__file__), SOURCE, predecessor.ARTICLE)
CONTROLS = (
    ("mark_partial_return_ready", "reader_at_cut",
     "(c.received.len()==52)", "(c.received.len()>=4)"),
    ("include_private_keys_in_peer_receive", "finish_at_cut",
     "got@==client.local().receive_key()", "got@==client.local().send_key()"),
    ("realize_other_key_from_received_peer", "agree_after_delivery",
     "cut::keys(c.input,c.raw)==Some((from_peer,to_peer))", "cut::keys(c.input,c.raw)==Some((to_peer,from_peer))"),
    ("allow_peer_to_use_all_sender_bytes", "observed_transport",
     "received:t.peer().prefix(),", "received:t.source(),"),
    ("count_preflight_refusal_as_physical_write", "observed_transport",
     "(calls.len()>0)==cut::route(c,second@)", "cut::route(c,second@)"),
    ("equate_sender_success_with_full_transfer", "observed_transport",
     "service_ok:calls==effects::committed(second@)", "service_ok:t.source().len()==52"),
)


def verify(work, exports, verus):
    flags = predecessor.dispatch.previous.returned.parent.tools.verify_flags(verus, exports, CRATE, predecessor.DEPENDENCIES)
    return check(work, flags)


def check(work, flags):
    actual = SOURCE.read_text()
    count = predecessor.base.strict([*flags, "--no-cheating", SOURCE], work)
    if count != 13:
        raise ValueError("different number of joined delivery obligations")
    for label, method, old, new in CONTROLS:
        if actual.count(old) != 1:
            raise ValueError("ambiguous joined mutation " + label)
        dest = work / label
        dest.mkdir()
        shutil.copy(predecessor.ARTICLE, dest / predecessor.ARTICLE.name)
        mutated = dest / SOURCE.name
        changed = actual.replace(old, new)
        mutated.write_text(changed)
        start = re.search(r"^pub (?:proof )?fn " + method + r"\b", changed, re.M)
        stop = re.search(r"^pub (?:open spec |proof )?fn ", changed[start.end():], re.M)
        lo = changed.count("\n", 0, start.start()) + 1
        hi = changed.count("\n", 0, start.end() + stop.start()) + 1 if stop else len(changed.splitlines()) + 1
        rc, log = predecessor.base.checked([*flags, "--verify-root", "--verify-function", method, mutated], dest)
        loc = re.findall(r"^error: (?:postcondition not satisfied|precondition not satisfied|assertion failed)"
                         r"\n\s*--> [^\n]*registered_delivery_observation\.rs:(\d+):\d+", log, re.M)
        if (not rc or not any(lo <= int(n) < hi for n in loc)
                or not re.search(r"^verification results:: 0 verified, 1 errors? \(partial verification with `--verify-\*`\)$", log, re.M)
                or re.search(r"error\[E|timeout|timed out|resource limit|rlimit", log, re.I)):
            raise ValueError("unexpected joined-cut rejection for " + label + "\n" + log)
    return count, sorted(label for label, *_ in CONTROLS)
