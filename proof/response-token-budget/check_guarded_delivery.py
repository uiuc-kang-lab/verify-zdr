"""Follow the qualified guarded publication through its scheduled receipt and private completion."""
import argparse
import json
from pathlib import Path
import re
import shutil
import tempfile

import check_guarded_dispatch as prior

HERE = Path(__file__).resolve().parent
BASE = "e387f8dea9f382bcb24ce7a029349e22d10a8492159eff43950161465e632c4b"
ORIGIN = "522eb1b52dd6a020d03d23a58f21a4f049dabf322817d3f0eee7bc5f319fff04"


def stage(work):
    prior.authenticate("receipt-origin-evidence.json", ORIGIN)
    receipt = prior.authenticate("guarded-dispatch-evidence.json", BASE)
    entry = prior.stage(work)
    if prior.sources(work) != receipt["staged_sha256"]:
        raise ValueError("different guarded dispatch stage")
    fresh = work / "fresh_publication.rs"
    prior.schedule.insert(fresh, "&&& crate::provider_origin::consecutive(e,o.order)",
        "\n            &&& e.key.0.0.handler().calls()==held.before().calls().push((o.order.request().skip(9),held.output(),held.completion()))")
    publication = work / "provider_publication.rs"
    prior.schedule.insert(publication, "&&& provider_origin::request(xs[i],o) && xs.len()==i+3",
                          "\n            &&& e.result.0.0==out.app && provider_origin::consecutive(e,o) && before.pending(0).unwrap().valid(o.request(),61440)"
                          "\n            &&& ({let h=before.pending(0).unwrap();before.handler().calls()==h.before().calls().push((o.request().skip(9),h.output(),h.completion()))})")
    for name in ("guarded_receipt_origin.rs", "guarded_delivery.rs"):
        shutil.copyfile(HERE / name, work / name)
    with entry.open("a") as f:
        f.write("pub mod guarded_receipt_origin;\npub mod guarded_delivery;\n")
    return entry


def verify(work, graph):
    receipt = prior.authenticate("scheduled-grant-evidence.json", prior.schedule.GRAPH_SHA)
    receiver = prior.guard.parent.driver.fair.adaptive.retained.receiver
    def authenticate():
        manifest = receiver.stopped.previous.manifest
        exports = graph / "applications/exports"
        if (manifest(exports, sorted(p.stem for p in exports.glob("*.vir"))) != receipt["application_exports_sha256"]
                or manifest(graph / "journals", (receiver.stopped.previous.NAME,)) != receipt["journal_exports_sha256"]):
            raise ValueError("different scheduled receipt compiler exports")
    authenticate()
    entry = stage(work)
    staged = prior.sources(work)
    inputs = [Path(__file__), HERE / "guarded_delivery.rs", HERE / "guarded_receipt_origin.rs"]
    pins = {p.name: prior.sha(p) for p in inputs}
    flags = prior.guard.parent.flags_for(graph, work)
    verifier = receiver.game.issued.base
    bodies = verifier.strict([*flags, "--no-cheating", "--compile", entry], work)
    source = work / "guarded_delivery.rs"
    original = source.read_text()
    changes = [
        ("release_another_socket", "take_private", "app.complete(0)", "app.complete(1)"),
        ("substitute_ciphertext_for_receipt", "received", "ciphertext:cipher,receipt,value:", "ciphertext:cipher.clone(),receipt:cipher,value:"),
    ]
    try:
        for name,method,before,after in changes:
            source.write_text(prior.guard.replace(original,before,after))
            rc,log = verifier.checked([*flags,"--verify-only-module","guarded_delivery","--verify-function",method,entry],work)
            if (rc != 1 or str(source)+":" not in log or not re.search(r"error: (postcondition not satisfied|assertion failed|precondition not satisfied)",log)
                    or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?\b",log)
                    or re.search(r"timed out|resource limit|internal error|error\[E",log,re.I)):
                raise ValueError(name+"\n"+log[-2500:])
    finally:
        source.write_text(original)
    authenticate()
    if prior.sources(work)!=staged or any(prior.sha(p)!=pins[p.name] for p in inputs):
        raise ValueError("guarded delivery inputs changed")
    return {"receipt_origin_sha256":ORIGIN,"guarded_dispatch_sha256":BASE,"scheduled_grant_sha256":prior.schedule.GRAPH_SHA,
            "verified_bodies":bodies,"rejected_changes":[name for name,*_ in changes],"staged_sha256":staged,"source_sha256":pins}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--graph-work",type=Path,required=True)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(verify(Path(tmp),args.graph_work.resolve()),sort_keys=True,indent=2))
