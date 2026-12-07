"""Preserve the addressed private receiver and active order across actual socket input and output."""
import argparse
import json
from pathlib import Path
import re
import sys
import tempfile


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "response-header-choice"))
import check_registered as registered

parent = registered.previous
PRESERVED = "final(self).request_bindings()==old(self).request_bindings()"

METHODS = ("server_receive", "client_receive", "progress", "returned", "input", "dispatch_read")


def replace_once(text, before, after):
    if text.count(before) != 1:
        raise ValueError("different request-binding source near " + before[:80])
    return text.replace(before, after)


def strengthen(source, method):
    start = source.index("fn " + method + "(&mut self,")
    end = source.index("    {", start)
    old = source[start:end]
    anchor = "ensures final(self).preserves_pending(old(self)),"
    new = replace_once(old, anchor, anchor + "\n            final(self).request_bindings()==old(self).request_bindings(),")
    return source[:start] + new + source[end:]


def attach(root):
    """Attach ghost source to a fresh copy of either qualified application crate."""
    text = root.read_text()
    anchor = "    pub closed spec fn port(&self)->P {self.port}"
    text = replace_once(text, anchor, anchor + """
    pub open spec fn request_binding(&self)->(nat,P,Option<Order>){
        (self.home(),self.port(),match self.account(){Account::Active(w)=>Some(w.order()),_=>None})
    }
""")
    root.write_text(text)
    steps = root.with_name("application_steps.rs.in")
    text = steps.read_text()
    anchor = "    pub closed spec fn seats(&self)->Seq<Seat<P,H>>{self.seats@}"
    text = replace_once(text, anchor, anchor + """
    pub open spec fn request_bindings(&self)->Seq<(nat,P,Option<Order>)>{
        self.seats().map(|_:int,seat:Seat<P,H>| seat.request_binding())
    }
""")
    for method in METHODS[:4]:
        text = strengthen(text, method)
    if root.name == "owned_application.rs":
        # Sockets::connected supplied this actual endpoint before the private
        # request was submitted. The subsequent packet call leaves slots intact.
        anchor = "&&& w.order().cut()==final(self).log() && w.order().cut().len()==old(self).log().len()+1"
        text = replace_once(text, anchor, anchor + """
                &&& borrowed_ideal_receipt::late_private_port::authenticated(*old(self),socket,w.order().ep())
                &&& final(self).raw().len()==old(self).raw().len()+1 && old(self).raw().is_prefix_of(final(self).raw())
                &&& final(self).raw().last().0.port==Input::InitiatorSend
                &&& final(self).raw().last().0.address==issued_inputs::replica(final(self).log().last().0)
                &&& final(self).raw().last().0.value==issued_inputs::tuple(final(self).log().last().1)""")
        submit_tail = "        proof {self.keep(old(self),Some(socket));}\n        result\n    }\n    fn owner("
        text = replace_once(text, submit_tail, """        proof {
            self.keep(old(self),Some(socket));
            if result==Outcome::Published {
                issued_outputs::issued_public::history(&old(self).hub().clients().run().relay());
                issued_outputs::issued_public::history(&self.hub().clients().run().relay());
            }
        }
        result
    }
    fn owner(""")
        expose_send(root.with_name("late_private_port.rs"))
    steps.write_text(text)
    inputs = root.with_name("application_input_steps.rs.in")
    text = inputs.read_text()
    for method in METHODS[4:]:
        text = strengthen(text, method)
    for call in ("ReadEnd::Packet(self.client_receive(id,bytes))",
                 "ReadEnd::Packet(self.server_receive(ctx,bytes,read))"):
        # Taking the completed reader changes only its framing state. Transfer the
        # original registry through this step before invoking the packet handler.
        text = replace_once(text, call, "proof {assert(self.request_bindings() =~= old(self).request_bindings());}\n                " + call)
    inputs.write_text(text)


def expose_send(port):
    text = port.read_text()
    anchor = "w.order().socket()==s && w.order().request()==seq![1u8]+zero()@+p.body().unwrap()"
    extra = """
                    && authenticated(*old(app),s,w.order().ep())
                    && old(app).log().is_prefix_of(final(app).log()) && w.order().cut()==final(app).log()
                    && w.order().cut().len()==old(app).log().len()+1
                    && w.order().finish()==old(app).hub().slots()[s as int].binding().finish_at.unwrap()
                    && w.order().approval()==old(app).hub().clients().approvals()[w.order().ep().attempt as int].accepted
                    && old(app).raw().is_prefix_of(final(app).raw()) && final(app).raw().len()==old(app).raw().len()+1
                    && final(app).raw().last().0.port==query_driver::Input::InitiatorSend
                    && final(app).raw().last().0.address==issued_inputs::replica(final(app).log().last().0)
                    && final(app).raw().last().0.value==issued_inputs::tuple(final(app).log().last().1)"""
    port.write_text(replace_once(text, anchor, anchor + extra))


def control(work, name, entry, dependencies, verus, exports):
    # An abstract caller needs continuity even when a complete read is refused.
    # Remove that specific source guarantee from the private callee, and check
    # that the public dispatch method cannot derive its own all-outcomes claim.
    steps = entry.with_name("application_steps.rs.in")
    inputs = entry.with_name("application_input_steps.rs.in")
    original = steps.read_text()
    first = original.index("fn server_receive(&mut self,")
    end = original.index("\n    {", first)
    contract = original[first:end]
    restricted = replace_once(contract, PRESERVED, "out==Outcome::Granted ==> " + PRESERVED)
    flags = parent.flags_for(verus, exports, name, dependencies, work)
    try:
        steps.write_text(original[:first] + restricted + original[end:])
        status, log = parent.game.issued.base.checked(
            [*flags, "--verify-root", "--verify-function", "Sessions::dispatch_read", entry], work)
    finally:
        steps.write_text(original)
    if (status != 1 or "error: postcondition not satisfied" not in log
            or str(inputs) + ":" not in log or PRESERVED not in log
            or not re.search(r"verification results:: \d+ verified, 1 errors? ", log)
            or re.search(r"resource limit|timed out|internal error|error\[E", log, re.I)):
        raise ValueError("unexpected result for a grant-only binding guarantee\n" + log[-2400:])


def stage(apps, lower, receiver):
    nodes, counts, affected = parent.stage_lower(apps, lower)
    tree_manifest = parent.handoff.identity.tree_manifest
    if (tree_manifest(nodes, affected) != receiver["application_trees_sha256"]
            or {n: counts[n] for n in affected} != receiver["application_verified"]):
        raise ValueError("different registered application source graph")
    changed = (parent.handoff.OWNED, parent.handoff.COMMITTED)
    for name in changed:
        attach(nodes[name][0])
    # Every downstream Rust archive must import the same rebuilt application type.
    rebuild = []
    for name, (_, deps) in nodes.items():
        if name in changed or any(d in rebuild for d in deps):
            rebuild.append(name)
    if rebuild != affected:
        raise ValueError("unexpected private-receiver dependency closure")
    return nodes, counts, rebuild


def check(work, cache):
    previous = registered.authenticate(registered.RECEIVER, registered.RECEIVER_SHA)
    _, profile, lower = parent.authenticated_inputs()
    verus = parent.handoff.route.qualified_tools(lower)
    if (previous["issued_game_sha256"] != lower["issued_game_sha256"] or
            any(previous[k] != lower[k] for k in ("rustc_sha256", "tools_sha256"))):
        raise ValueError("different issued game or toolchain for the registered applications")
    source = Path(__file__).resolve()
    refs = parent.handoff.source_hashes((source,))
    apps = work / "applications"
    nodes, counts, rebuild = stage(apps, lower, previous)
    trees = parent.handoff.identity.tree_manifest(nodes, rebuild)
    manifest = parent.stopped.previous.manifest
    pins = {}
    supplied = None
    if cache is not None:
        supplied = cache.resolve(strict=True) / "applications/exports"
        if manifest(supplied, nodes) != registered.APP_EXPORTS:
            raise ValueError("different registered compiler exports")
        for name in nodes:
            for filename in (name + ".vir", "lib" + name + ".rlib"):
                pins[filename] = registered.sha(supplied / filename)
    parent.handoff.identity.verify(apps, nodes, counts, rebuild, verus, supplied, pins)
    exports = apps / "exports"
    compiler_manifest = manifest(exports, nodes)
    names = parent.stopped.previous.application_imports(lower["dependency_closure"])
    if names != profile["imported_crates"]:
        raise ValueError("different response-journal dependencies")
    n, digest = parent.compile_calibration(work / "journals", verus, exports, names, profile)
    journal_manifest = manifest(work / "journals", (parent.stopped.previous.NAME,))
    if n != previous["response_calibration_verified"] or digest != previous["response_round_source_sha256"]:
        raise ValueError("different response-round consumer")
    control(work, parent.handoff.OWNED, *nodes[parent.handoff.OWNED], verus, exports)
    if (parent.handoff.identity.tree_manifest(nodes, rebuild) != trees
            or manifest(exports, nodes) != compiler_manifest or parent.handoff.source_hashes((source,)) != refs):
        raise ValueError("changed request-binding proof input")
    return {
        "receiver_evidence_sha256": registered.RECEIVER_SHA,
        "application_verified": {name: counts[name] for name in rebuild},
        "application_exports_sha256": compiler_manifest, "journal_exports_sha256": journal_manifest,
        "application_trees_sha256": trees, "response_calibration_verified": n,
        "response_round_source_sha256": digest,
        "preserving_methods": list(METHODS), "published_submission": "owned_application::borrowed_ideal_receipt::late_private_port::send",
        "rejected_change": "preserve_bindings_only_on_granted_server_read",
        "issued_game_sha256": lower["issued_game_sha256"],
        "source_sha256": refs, "rustc_sha256": lower["rustc_sha256"], "tools_sha256": lower["tools_sha256"],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--qualified-work", type=Path, help="authenticated registered-application input cache")
    parser.add_argument("--work", type=Path, help="new directory to retain the coherent compiler outputs")
    args = parser.parse_args()
    if args.work is not None:
        args.work.mkdir()
        result = check(args.work.resolve(), args.qualified_work)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            result = check(Path(tmp), args.qualified_work)
    print(json.dumps(result, sort_keys=True, indent=2))
