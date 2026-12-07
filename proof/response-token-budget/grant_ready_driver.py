"""Carry the first server grant through the fresh source driver and its batch results."""
import json
from pathlib import Path
import re
import shutil

import check_fair_word as fair
from continuity import replace_once

HERE = Path(__file__).resolve().parent
MODULES = (*fair.MODULES, "admission", "client", "submission", "retained_request",
           "source_publication", "retained_publication", "fresh_request", "fresh_publication", "fresh_batch")


def add_contracts(work):
    request = work / "fresh_request.rs"
    text = request.read_text()
    condition = "&&& w.grant()==Some(final(app).log()) && w.order().ep().context==ctx"
    # The underlying dispatch on this single seat, then the enclosing wire relay.
    if text.count(condition) != 2:
        raise ValueError("fresh request dispatch or relay changed")
    text = text.replace(condition, condition + "\n            &&& final(app).response_due(0)")
    condition = "&&& w.grant()==Some(final(app).log()) && w.order()==o.order && o.order.ep().context==ctx"
    request.write_text(replace_once(text, condition, condition + "\n            &&& final(app).response_due(0)"))
    publication = work / "fresh_publication.rs"
    condition = "(out.stage is Issued)==out.trace@.is_some(), !(out.stage is MissingEndpoint),"
    publication.write_text(replace_once(publication.read_text(), condition, condition + " !(out.stage is NotDue),"))
    batch = work / "fresh_batch.rs"
    condition = "&&& !(self.class@ is MissingEndpoint) && !(self.class@ is Unreturned)"
    batch.write_text(replace_once(batch.read_text(), condition, condition + " && !(self.class@ is NotDue)"))


def check(work, graph):
    work.mkdir()
    retained = fair.adaptive.retained
    sha = retained.registered.sha
    receiver = retained.receiver
    coin_tree = fair.SAMPLER.with_name("causal_coin_tree.rs")
    if sha(fair.SAMPLER) != fair.SAMPLER_SHA:
        raise ValueError("different fair-bit game proof")
    sample = json.loads(fair.SAMPLER.read_bytes())
    for path in (coin_tree, fair.ROOT / "tee/boundary/src/finite_oracle.rs"):
        if sha(path) != sample["inputs_sha256"][str(path.relative_to(fair.ROOT))]:
            raise ValueError("different finite game source " + path.name)
    sources = [HERE / (name + ".rs") for name in MODULES]
    inputs = [*sources, coin_tree, Path(__file__).resolve(), HERE / "submission_binding.py"]
    pins = {path.name: sha(path) for path in inputs}
    for path in [*sources, coin_tree]:
        shutil.copyfile(path, work / path.name)
    retained.strengthen(work / "submission.rs")
    add_contracts(work)
    entry = work / "lib.rs"
    entry.write_text("""use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use confined_boundary::finite_oracle::{self,Law,expectation,weight};
#[cfg(verus_keep_ghost)] pub mod causal_coin_tree;
""" + "".join(f"pub mod {name};\n" for name in MODULES))
    _, profile, lower = receiver.authenticated_inputs()
    verus = receiver.handoff.route.qualified_tools(lower)
    names = sorted(set(profile["imported_crates"]) | {"cli_input"})
    flags = receiver.flags_for(verus, graph / "applications/exports", "fresh_grant_driver", names, work)
    name = receiver.stopped.previous.NAME
    journals = graph / "journals"
    flags.extend(["-L", f"dependency={journals}", "--extern", f"{name}={journals}/lib{name}.rlib",
                  "--import", f"{name}={journals}/{name}.vir"])
    verifier = receiver.game.issued.base
    checked = verifier.strict([*flags, "--no-cheating", "--compile", entry], work)
    request = work / "fresh_request.rs"
    original = request.read_text()
    marker = "&&& w.grant()==Some(final(app).log()) && w.order()==o.order && o.order.ep().context==ctx"
    try:
        request.write_text(replace_once(original, marker + "\n            &&& final(app).response_due(0)", marker))
        rc, log = verifier.checked([*flags, "--verify-only-module", "fresh_publication",
                                    "--verify-function", "run", entry], work)
    finally:
        request.write_text(original)
    if (rc != 1 or "postcondition not satisfied" not in log or "!(out.stage is NotDue)" not in log
            or not re.search(r"verification results:: \d+ verified, 1 errors?\b", log)
            or re.search(r"timed out|resource limit|internal error|error\[E", log, re.I)):
        raise ValueError("unexpected verifier result after removing the first grant readiness guarantee\n" + log[-2400:])
    if any(sha(p) != pins[p.name] for p in inputs):
        raise ValueError("source changed during qualification")
    staged = {name: sha(work / name) for name in ("submission.rs", "fresh_request.rs", "fresh_publication.rs",
                                                   "fresh_batch.rs", "lib.rs")}
    return {"verified_bodies": checked, "source_sha256": pins, "staged_sha256": staged,
            "rejected_change": "omit_first_grant_readiness"}
