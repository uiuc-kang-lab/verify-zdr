"""Verify that the fresh driver's current submission uses the selected provider's enrolled pair."""
import argparse
import json
from pathlib import Path
import re
import shutil
import tempfile

import grant_ready_driver as driver
import provider_graph

HERE = Path(__file__).resolve().parent
GRAPH_SHA = "7d53ba1b1c79ef8adea17a5d42e48502602ba6cb5456cc761e4dc5ef00cfae70"
replace = driver.replace_once


def insert(path, anchor, extra, expected=1):
    text = path.read_text()
    if text.count(anchor) != expected:
        raise ValueError("unexpected number of occurrences of " + anchor)
    path.write_text(text.replace(anchor, anchor + extra))


def attach(work):
    request = work / "fresh_request.rs"
    insert(request, "&&& final(app).response_due(0)", "\n            &&& final(app).log().len()==old(app).log().len()+1", 3)
    # Request header/body transport and delivery to the reader perform no game calls.
    pure = "ensures final(app).valid(),final(app).request_bindings()==old(app).request_bindings(),\n{"
    text = request.read_text()
    if text.count(pure) != 2:
        raise ValueError("request frame or input contract changed")
    request.write_text(text.replace(pure, pure.replace("\n{", "\n        final(app).log()==old(app).log(),\n{")))
    # Forward the single current issued operation through the recording wrappers.
    patch = """
                &&& old(app).log().is_prefix_of(final(app).log()) && final(app).log().len()<=old(app).log().len()+1
                &&& old(app).log().len()<final(app).log().len() ==> ({
                    let order=old(app).seats()[s as int].account()->Active_0.order();
                    let last=final(app).log().last();
                    &&& last.0==query_driver::Call{channel:query_driver::Input::ResponderSend,context:order.ep().context,session:0}
                    &&& last.1 matches wire_origin::Payload::Response(v,false) && v@==msg
                })"""
    insert(work / "source_publication.rs", "&&& c.initial_header()==raw_length(e,s).is_some()", patch)
    retained = work / "retained_publication.rs"
    insert(retained, "&&& prepared.preparation(old(app),socket,true) && w.order()==origin.order",
           """
            &&& prepared.log()==old(app).log() && w.grant()==old(app).seats()[socket as int].account()->Active_0.grant()
            &&& prepared.log().is_prefix_of(final(app).log()) && final(app).log().len()<=prepared.log().len()+1
            &&& prepared.log().len()<final(app).log().len() ==> ({
                let last=final(app).log().last();
                &&& last.0==query_driver::Call{channel:query_driver::Input::ResponderSend,context:origin.order.ep().context,session:0}
                &&& last.1 matches wire_origin::Payload::Response(v,false) && v@==held.bytes()
            })""")
    publication = work / "fresh_publication.rs"
    insert(publication, "&&& out.origin@.is_some() && out.stage is Issued",
           "\n            &&& crate::provider_origin::consecutive(e,o.order)")
    anchor = "Some((result,record))=>{issued=result;trace=record;Stage::Issued}"
    text = publication.read_text()
    publication.write_text(replace(text, anchor, """Some((result,record))=>{
                                proof {
                                    let e=record@.unwrap();let p=e.key.0.0;
                                    let seat=p.seats()[0];let w=seat.account()->Active_0;
                                    assert(seat.valid::<C>(p.log()));
                                    assert(w.valid::<C>());
                                    assert(crate::provider_origin::consecutive(e,o.order));
                                }
                                issued=result;trace=record;Stage::Issued
                            }"""))


def stage(work):
    fair = driver.fair
    sha = fair.adaptive.retained.registered.sha
    old = json.loads((HERE / "grant-ready-evidence.json").read_bytes())["fresh_driver"]
    for n, digest in old["source_sha256"].items():
        src = fair.SAMPLER.with_name(n) if n == "causal_coin_tree.rs" else HERE / n
        if sha(src) != digest:
            raise ValueError("different first-grant input " + n)
        if src.suffix == ".rs":
            shutil.copyfile(src, work / n)
    fair.adaptive.retained.strengthen(work / "submission.rs")
    driver.add_contracts(work)
    entry = work / "lib.rs"
    entry.write_text("""use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use confined_boundary::finite_oracle::{self,Law,expectation,weight};
#[cfg(verus_keep_ghost)] pub mod causal_coin_tree;
""" + "".join(f"pub mod {n};\n" for n in driver.MODULES))
    if any(sha(work / n) != d for n, d in old["staged_sha256"].items()):
        raise ValueError("different qualified first-grant driver")
    extras = ("source_cipher", "provider_origin", "selected_provider", "provider_publication")
    for n in extras:
        shutil.copyfile(HERE / (n + ".rs"), work / (n + ".rs"))
    with entry.open("a") as f:
        for n in extras:
            f.write(f"pub mod {n};\n")
    attach(work)
    return entry, {n + ".rs": sha(HERE / (n + ".rs")) for n in extras}


def flags_for(graph, work):
    receiver = driver.fair.adaptive.retained.receiver
    _, profile, lower = receiver.authenticated_inputs()
    verus = receiver.handoff.route.qualified_tools(lower)
    flags = receiver.flags_for(verus, graph / "applications/exports", "enrolled_response",
                               sorted(set(profile["imported_crates"]) | {"cli_input"}), work)
    name = receiver.stopped.previous.NAME
    journals = graph / "journals"
    return [*flags, "-L", f"dependency={journals}", "--extern", f"{name}={journals}/lib{name}.rlib",
            "--import", f"{name}={journals}/{name}.vir"]


def verify(work, graph, graph_record):
    import provider_controls

    sha = provider_graph.grant.registered.sha
    receipt = json.loads(graph_record.read_bytes())
    if sha(graph_record) != GRAPH_SHA or receipt["grant_evidence_sha256"] != provider_graph.RECEIPT:
        raise ValueError("different provider graph qualification")
    receiver = driver.fair.adaptive.retained.receiver
    manifest = receiver.stopped.previous.manifest
    name = receiver.stopped.previous.NAME
    graph_nodes = [p.stem for p in (graph / "applications/exports").glob("*.vir")]
    def check_graph():
        if (manifest(graph / "applications/exports", graph_nodes) != receipt["application_exports_sha256"]
                or manifest(graph / "journals", (name,)) != receipt["journal_exports_sha256"]):
            raise ValueError("different selected-provider compiler inputs")
    check_graph()
    entry, pins = stage(work)
    pins.update({p.name:sha(p) for p in (Path(__file__), Path(provider_controls.__file__))})
    staged = {p.name:sha(p) for p in work.glob("*.rs")}
    verifier = receiver.game.issued.base
    flags = flags_for(graph, work)
    bodies = verifier.strict([*flags, "--no-cheating", "--compile", entry], work)
    rejected = provider_controls.check(work, flags, entry)
    publication = work / "fresh_publication.rs"
    original = publication.read_text()
    condition = "            &&& crate::provider_origin::consecutive(e,o.order)"
    try:
        publication.write_text(replace(original, condition, ""))
        status, log = verifier.checked([*flags,"--verify-only-module","provider_publication",
                                       "--verify-function","run",entry],work)
    finally:
        publication.write_text(original)
    if (status != 1 or "precondition not satisfied" not in log or "provider_origin::chain" not in log
            or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?\b", log)
            or re.search(r"timed out|resource limit|internal error|error\[E", log, re.I)):
        raise ValueError("unexpected verifier result after removing the origin of the three calls\n" + log[-2500:])
    check_graph()
    if {p.name:sha(p) for p in work.glob("*.rs")} != staged or any(sha(HERE / n)!=v for n,v in pins.items()):
        raise ValueError("provider qualification sources changed")
    return {"provider_graph_sha256":GRAPH_SHA,"source_sha256":pins,"staged_sha256":staged,
            "verified_bodies":bodies,"rejected_changes":[*rejected,"omit_consecutive_call_origin"]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--graph-work", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        result = verify(Path(tmp), args.graph_work.resolve(), HERE / "provider-graph-evidence.json")
    print(json.dumps(result, sort_keys=True, indent=2))
