"""Qualify the active order, first grant, guarded enrollment and final transport in one fresh run."""
import argparse
import json
from pathlib import Path
import re
import shutil
import tempfile

import check_approved_provider as guard
import scheduled_driver as schedule

HERE = Path(__file__).resolve().parent
APPROVED = "61ad4f19d1fa9257d492d6c147cd77d803113f89a6bc52d10d7dd992d6fd1d3a"
SCHEDULED = "7ccb2d8eede70e2fc9fda70f91655570d69819338744b44afd7d71ea9d6a7ac9"
sha = guard.sha


def authenticate(name, digest):
    path = HERE / name
    if sha(path) != digest:
        raise ValueError("different qualification receipt " + name)
    receipt = json.loads(path.read_bytes())
    if any(sha(HERE / n) != d for n, d in receipt["source_sha256"].items()):
        raise ValueError("changed qualified sources for " + name)
    return receipt


def sources(work):
    return {p.name: sha(p) for p in work.glob("*.rs")}


def stage(work):
    approved = authenticate("approved-provider-evidence.json", APPROVED)
    scheduled = authenticate("scheduled-driver-evidence.json", SCHEDULED)
    entry = guard.stage(work)
    if sources(work) != approved["staged_sha256"]:
        raise ValueError("different approved driver stage")
    schedule.strengthen(work)
    # The guard adds the key match and binding match to the same provider run
    # that carries scheduler eligibility. Every other scheduled input is identical.
    for n, d in scheduled["staged_sha256"].items():
        if n not in ("lib.rs", "selected_provider.rs", "provider_publication.rs") and sha(work / n) != d:
            raise ValueError("different scheduled driver stage " + n)

    transport = work / "guarded_transport.rs"
    shutil.copyfile(HERE / transport.name, transport)
    provider = work / "selected_provider.rs"
    with provider.open("a") as f:
        f.write('\n#[path="guarded_transport.rs"] pub mod guarded_transport;\n')
    publication = work / "provider_publication.rs"
    schedule.insert(publication, "&&& provider_origin::request(xs[i],o) && xs.len()==i+3", """
            &&& raw::addressed(xs[i+2],o.ep().context,msg)
            &&& provider.current_transport() matches Some(pair) && pair.valid()
                && pair.stable_keys(&provider.enrolled().unwrap())
                && pair.session().key==o.approval().key && pair.session().binding==o.approval().binding
                && pair.stage()==Phase::ResponseOnWire && pair.on_wire()==Some((msg,xs[i+2].1.unwrap()->Response_1@))
            &&& raw::raw_length(e,0)==Some(msg.len()+16)""")
    schedule.insert(publication, "port.first_response(i,o.ep().context,o.ciphertext(),msg);",
                    "\n                port.last_seal(o.ep().context,msg);")
    return entry


def controls(work, flags, entry, verifier):
    changes = [
        ("ignore_approved_static_key", "offer_guard", "check",
         "same_digest(key,&o.key) && same_digest(expected,b.bytes())", "same_digest(expected,b.bytes())"),
        ("accept_foreign_binding", "offer_guard", "check",
         "same_digest(key,&o.key) && same_digest(expected,b.bytes())", "same_digest(key,&o.key)"),
        ("drop_common_digest", "approved_provider", "approved",
         "forall|v:Seq<u8>| (#[trigger] C::digest(v))@==P::sha(v)", "true"),
        ("skip_guard_at_context", "selected_provider", "Engine::select",
         "if crate::offer_guard::check(&mut self.digest,&self.key,&self.binding,nonce,&w)", "if true"),
        ("omit_first_grant_dispatch", "fresh_publication", "run",
         "&&& out.app.log().len()==e.key.0.0.log().len()+1\n            &&& raw::addressed(out.app.raw().last(),o.order.ep().context,held.bytes())", ""),
        ("substitute_initial_transport", "guarded_transport", "Port::last_seal",
         "Some(engine)=>Some(engine.pair)", "Some(engine)=>Some(engine.origin@)"),
    ]
    for label, module, method, before, after in changes:
        file = work / (module + ".rs")
        original = file.read_text()
        target = {"fresh_publication": "provider_publication", "guarded_transport": "selected_provider::guarded_transport"}.get(module, module)
        try:
            file.write_text(guard.replace(original, before, after))
            rc, log = verifier.checked([*flags, "--verify-only-module", target, "--verify-function", method, entry], work)
        finally:
            file.write_text(original)
        where = work / (target.split("::")[-1] + ".rs")
        if (rc != 1 or str(where) + ":" not in log
                or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?\b", log)
                or not re.search(r"error: (postcondition not satisfied|precondition not satisfied|assertion failed)", log)
                or re.search(r"timed out|resource limit|internal error|error\[E", log, re.I)):
            raise ValueError(label + "\n" + log[-3000:])
    return [label for label, *_ in changes]


def verify(work, graph):
    receipt = authenticate("scheduled-grant-evidence.json", schedule.GRAPH_SHA)
    receiver = guard.parent.driver.fair.adaptive.retained.receiver
    manifest = receiver.stopped.previous.manifest

    def check_graph():
        exports = graph / "applications/exports"
        crates = sorted(p.stem for p in exports.glob("*.vir"))
        if (manifest(exports, crates) != receipt["application_exports_sha256"] or
                manifest(graph / "journals", (receiver.stopped.previous.NAME,)) != receipt["journal_exports_sha256"]):
            raise ValueError("different scheduled compiler exports")

    check_graph()
    inputs = [Path(__file__), HERE / "guarded_transport.rs"]
    pins = {p.name: sha(p) for p in inputs}
    entry = stage(work)
    staged = sources(work)
    flags = guard.parent.flags_for(graph, work)
    verifier = receiver.game.issued.base
    count = verifier.strict([*flags, "--no-cheating", "--compile", entry], work)
    rejected = controls(work, flags, entry, verifier)
    check_graph()
    if sources(work) != staged or {p.name: sha(p) for p in inputs} != pins:
        raise ValueError("guarded dispatch qualification inputs changed")
    return {"verified_bodies": count, "rejected_changes": rejected,
            "approved_provider_sha256": APPROVED, "scheduled_driver_sha256": SCHEDULED,
            "scheduled_grant_sha256": schedule.GRAPH_SHA, "source_sha256": pins, "staged_sha256": staged}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--graph-work", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        result = verify(Path(temp), args.graph_work.resolve())
    print(json.dumps(result, indent=2, sort_keys=True))
