"""Verify that the enabled read after the fresh first grant dispatches the parked response."""
import argparse
import json
from pathlib import Path
import re
import tempfile

import provider_driver as prior

HERE = Path(__file__).resolve().parent
DRIVER_SHA = "571c0c8ab870a6c5cd41ccc7363c7d3b3e02c5f5afd089fcf0fdaf7121ae4394"
GRAPH_SHA = "60fa029247720d4076e2e7d11cbb3c36c293f087068940bbaf1e33077b9b729c"
sha = prior.provider_graph.grant.registered.sha
insert = prior.insert


def strengthen(work):
    request = work / "fresh_request.rs"
    insert(request, "&&& final(app).response_due(0)",
           "\n            &&& final(app).response_permitted(w.order().ep().context,w.order().ep().attempt)", 3)
    policy = work / "interval_policy.rs"
    insert(policy, "pub open spec fn prefix(body:u32,k:usize)->Seq<u8> { full_record::header(body).take(k as int) }", """

pub open spec fn permitted<C:Primitives,G:RawPort,R:ApplicationRoute,H:real::Checkpoint,P:real::PrivatePort<H>>(
    app:&real::Sessions<'_,C,G,R,H,P>,s:usize)->bool {
    let ep=app.seats()[s as int].account()->Active_0.order().ep();
    app.response_permitted(ep.context,ep.attempt)
}""")
    insert(policy, "&&& t.origin(old(app).log(),final(app).log(),enabled)",
           "\n        &&& enabled && permitted(old(app),socket) ==> final(app).log().len()==old(app).log().len()+1", 2)
    # The dispatcher and recorded-step wrappers use the same source call.
    # Put the derived length in the witness so a different action cannot provide it.
    mixed = work / "mixed_sizing.rs"
    pat = "&& t.origin(old(app).log(),final(app).log(),on)"
    insert(mixed, pat, "\n                        && ((on && interval_policy::permitted(old(app),s)) ==> final(app).log().len()==old(app).log().len()+1)", 3)
    raw = work / "source_publication.rs"
    insert(raw, "&&& c.initial_header()==raw_length(e,s).is_some()", """
                &&& (e.row().public.0==Action::Submit(s,true,4) && ip::permitted(old(app),s))
                    ==> final(app).log().len()==old(app).log().len()+1""")
    retained = work / "retained_publication.rs"
    insert(retained, "&&& prepared.preparation(old(app),socket,true) && w.order()==origin.order", """
            &&& (e.row().public.0==mixed::Action::Submit(socket,true,4) && ip::permitted(old(app),socket))
                ==> final(app).log().len()==prepared.log().len()+1""")
    publication = work / "fresh_publication.rs"
    insert(publication, "out.stage matches Stage::Cap(n) ==> n!=61440,", """
        out.stage matches Stage::Cap(n) ==> (out.origin@ matches Some(o) && o.order.ep().response==n),
        (out.stage is Issued)==(out.origin@ matches Some(o) && o.order.ep().response==61440 && !(out.stage is GrantRefused)),""")
    insert(publication, "&&& crate::provider_origin::consecutive(e,o.order)", """
            &&& out.app.log().len()==e.key.0.0.log().len()+1
            &&& raw::addressed(out.app.raw().last(),o.order.ep().context,held.bytes())""")
    anchor = "match retained_publication::recorded("
    publication.write_text(prior.replace(publication.read_text(), anchor,
        "let ghost grant_app=app;\n                        assert(ip::permitted(&grant_app,0));\n                        " + anchor))
    insert(publication, "assert(crate::provider_origin::consecutive(e,o.order));", """
                                    assert(e.row().public.0==mixed::Action::Submit(0,true,4));
                                    assert(app.log().len()==p.log().len()+1);
                                    issued_outputs::issued_public::history(&app.hub().clients().run().relay());
                                    crate::provider_origin::chain(e,o.order);
                                    assert(app.raw().len()==p.log().len()+1);""")
    provider = work / "provider_publication.rs"
    insert(provider, "!(out.stage is MissingEndpoint),", """
        fresh::vote(out.issued)==(out.stage is Issued),
        fresh::vote(out.issued)==(out.origin@ matches Some(o) && o.order.ep().response==61440 && !(out.stage is GrantRefused)),
        out.stage is Issued || out.stage is StartStopped || out.stage is GrantRefused || out.stage is Cap,""")
    insert(provider, "&&& provider_origin::request(xs[i],o)", " && xs.len()==i+3")


def stage(work):
    record = HERE / "provider-driver-evidence.json"
    if sha(record) != DRIVER_SHA:
        raise ValueError("different prior provider driver receipt")
    receipt = json.loads(record.read_bytes())
    if any(sha(HERE / n) != digest for n, digest in receipt["source_sha256"].items()):
        raise ValueError("different prior provider driver source")
    entry, _ = prior.stage(work)
    if {p.name: sha(p) for p in work.glob("*.rs")} != receipt["staged_sha256"]:
        raise ValueError("different qualified driver inputs")
    strengthen(work)
    return entry


def check(work, graph, receipt):
    receiver = prior.driver.fair.adaptive.retained.receiver
    files = list((graph / "applications/exports").glob("*.vir"))
    name = receiver.stopped.previous.NAME
    manifest = receiver.stopped.previous.manifest

    def authenticate():
        if (manifest(graph / "applications/exports", [p.stem for p in files]) != receipt["application_exports_sha256"]
                or manifest(graph / "journals", (name,)) != receipt["journal_exports_sha256"]):
            raise ValueError("different scheduler exports")
    authenticate()
    entry = stage(work)
    digest = sha(Path(__file__))
    staged = {p.name: sha(p) for p in work.glob("*.rs")}
    flags = prior.flags_for(graph, work)
    verifier = receiver.game.issued.base
    bodies = verifier.strict([*flags, "--no-cheating", "--compile", entry], work)
    # The prior provider theorem already accepted either zero or one appended
    # row. Erasing the guaranteed dispatch must break unconditional acceptance.
    module = work / "fresh_publication.rs"
    original = module.read_text()
    marker = """&&& out.app.log().len()==e.key.0.0.log().len()+1
            &&& raw::addressed(out.app.raw().last(),o.order.ep().context,held.bytes())"""
    try:
        module.write_text(prior.replace(original, marker, ""))
        rc, log = verifier.checked([*flags, "--verify-only-module", "provider_publication",
                                    "--verify-function", "run", entry], work)
    finally:
        module.write_text(original)
    if (rc != 1 or "error: postcondition not satisfied" not in log or "provider_publication.rs:" not in log
            or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?\b", log)
            or re.search(r"timed out|resource limit|internal error|error\[E", log, re.I)):
        raise ValueError("unexpected verification result when first-grant dispatch is removed\n" + log[-3000:])
    authenticate()
    if sha(Path(__file__)) != digest or {p.name: sha(p) for p in work.glob("*.rs")} != staged:
        raise ValueError("scheduler driver inputs changed")
    return {
        "verified_bodies": bodies,
        "prior_driver_sha256": DRIVER_SHA,
        "source_sha256": {Path(__file__).name: digest},
        "staged_sha256": staged,
        "rejected_change": "omit_first_grant_dispatch",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--graph-work", type=Path, required=True)
    args = parser.parse_args()
    graph_record = HERE / "scheduled-grant-evidence.json"
    if sha(graph_record) != GRAPH_SHA:
        raise ValueError("different scheduler graph receipt")
    receipt = json.loads(graph_record.read_bytes())
    if any(sha(HERE / n) != digest for n, digest in receipt["source_sha256"].items()):
        raise ValueError("changed scheduler qualification sources")
    with tempfile.TemporaryDirectory() as tmp:
        result = check(Path(tmp), args.graph_work.resolve(), receipt)
    result["scheduler_graph_sha256"] = GRAPH_SHA
    print(json.dumps(result, indent=2, sort_keys=True))
