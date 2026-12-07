"""Qualify the one-use issuer log argument for a returned private result and its raw receipt."""
import argparse
import json
from pathlib import Path
import re
import shutil
import tempfile

import check_guarded_dispatch as prior

HERE = Path(__file__).resolve().parent


def verify(work, graph):
    receipt = prior.authenticate("scheduled-grant-evidence.json", prior.schedule.GRAPH_SHA)
    receiver = prior.guard.parent.driver.fair.adaptive.retained.receiver
    exports = graph / "applications/exports"
    manifest = receiver.stopped.previous.manifest

    def check_graph():
        if (manifest(exports, sorted(p.stem for p in exports.glob("*.vir"))) != receipt["application_exports_sha256"]
                or manifest(graph / "journals", (receiver.stopped.previous.NAME,)) != receipt["journal_exports_sha256"]):
            raise ValueError("different scheduled application exports")
    check_graph()
    original = HERE / "guarded_receipt_origin.rs"
    src = work / original.name
    shutil.copyfile(original, src)
    pins = {p.name: prior.sha(p) for p in (Path(__file__), original)}
    flags = prior.guard.parent.flags_for(graph, work)
    verifier = receiver.game.issued.base
    bodies = verifier.strict([*flags, "--no-cheating", "--compile", src], work)
    changes = [
        ("identify_two_different_lanes", "same_cut", "a.last().0==b.last().0,", "a.last().0.channel==b.last().0.channel,"),
        ("misaddress_the_receipt", "receipt_event", "context:o.ep().context,session:o.ep().attempt})",
         "context:o.ep().context,session:1})"),
    ]
    text = src.read_text()
    try:
        for label, method, before, after in changes:
            src.write_text(prior.guard.replace(text, before, after))
            rc, log = verifier.checked([*flags, "--verify-root", "--verify-function", method, src], work)
            if (rc != 1 or str(src) + ":" not in log
                    or not re.search(r"error: (assertion failed|postcondition not satisfied|precondition not satisfied)",log)
                    or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?\b",log)
                    or re.search(r"timed out|resource limit|internal error|error\[E",log,re.I)):
                raise ValueError(label + "\n" + log[-2200:])
    finally:
        src.write_text(text)
    check_graph()
    if any(prior.sha(HERE / n) != d for n,d in pins.items()) or prior.sha(src) != pins[original.name]:
        raise ValueError("receipt origin inputs changed")
    return {"verified_bodies": bodies, "source_sha256": pins, "scheduled_grant_sha256": prior.schedule.GRAPH_SHA,
            "rejected_changes": [label for label, *_ in changes]}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--graph-work",type=Path,required=True)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(verify(Path(tmp),args.graph_work.resolve()),sort_keys=True,indent=2))
