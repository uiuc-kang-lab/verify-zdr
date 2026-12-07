"""Check eager classified reply, delayed physical publication and the ticket's exact Noise split."""
from pathlib import Path
import re

import check_issued_delivery_cut as base

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "deferred_registered_bridge.rs"
CRATE = "deferred_registered_bridge"
INPUTS = (Path(__file__), SOURCE)
CONTROLS = (
    ("equate_full_deferred_transfer_with_completed_flush", "publish",
     "t.source().len()==52 && !ok ==> out.2.is_none()", "t.source().len()==52 && !ok ==> out.2.is_some()"),
    ("swap_deferred_ticket_sealing_key", "ticket",
     "rx@==t.sealer().send_key()", "rx@==t.sealer().receive_key()"),
)


def verify(work, exports, verus):
    flags = base.dispatch.previous.returned.parent.tools.verify_flags(verus, exports, CRATE, base.DEPENDENCIES)
    return check(work, flags)


def check(work, flags):
    count = base.base.strict([*flags, "--no-cheating", SOURCE], work)
    if count != 3:
        raise ValueError("different number of deferred bridge obligations")
    src = SOURCE.read_text()
    for label, method, anchor, replacement in CONTROLS:
        if src.count(anchor) != 1:
            raise ValueError("ambiguous change for " + label)
        directory = work / label
        directory.mkdir()
        target = directory / SOURCE.name
        target.write_text(src.replace(anchor, replacement))
        start = re.search(r"^pub fn " + method + r"\b", src, re.M)
        next_method = re.search(r"^pub fn ", src[start.end():], re.M)
        lo = src.count("\n", 0, start.start()) + 1
        hi = src.count("\n", 0, start.end() + next_method.start()) + 1 if next_method else len(src.splitlines()) + 1
        rc, log = base.base.checked([*flags, "--verify-root", "--verify-function", method, target], directory)
        rejected = re.findall(r"^error: (?:postcondition not satisfied|assertion failed)\n\s*--> [^\n]*"
                              + re.escape(SOURCE.name) + r":(\d+):\d+", log, re.M)
        if (not rc or not any(lo <= int(n) < hi for n in rejected)
                or not re.search(r"^verification results:: 0 verified, 1 errors? \(partial verification with `--verify-\*`\)$", log, re.M)
                or re.search(r"error\[E|timeout|timed out|resource limit|rlimit", log, re.I)):
            raise ValueError("unexpected deferred bridge rejection for " + label + "\n" + log)
    return count, sorted(label for label, *_ in CONTROLS)
