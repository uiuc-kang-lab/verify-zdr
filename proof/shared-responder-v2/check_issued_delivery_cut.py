#!/usr/bin/env python3
"""Verify synchronous issued-key decisions, physical sender returns and one-sided peer delivery."""
import argparse
import json
from pathlib import Path
import re
import tempfile

import check_classified_dispatch as dispatch
import check_issued_membership as membership
from check_issued_external import receipt

HERE = Path(__file__).resolve().parent
ARTICLE = HERE / "issued_delivery_cut.rs"
CRATE = "issued_delivery_cut"
DEPENDENCIES = ("confined_boundary", "query_driver", "wire_origin", "issued_inputs", "application_frame", "issued_outputs")
PARENT = dispatch.HERE / "classified-dispatch-evidence.json"
PIN = "b86911b9680cf306bc5ec369c2aef80c94c18076d73314e6e6a11cfa18ca35be"
base = dispatch.previous.base

CONTROLS = (
    ("reverse_registered_split", "registered_return",
     "rx@==c.local().send_key() && tx==send", "rx@==c.local().receive_key() && tx==send"),
    ("expose_keys_from_protected_packet", "wire_projection",
     "keys(event,protected).is_none()", "keys(event,protected)==Some((a,b))"),
    ("suppress_raw_effect_until_physical_return", "current_effect",
     "==issued_outputs::effects(prior).push(PrivateView::External(ctx,first,second,rx,tx))", "==issued_outputs::effects(prior)"),
    ("require_relay_to_deliver_all_sent_bytes", "forward_cut",
     "c.received.is_prefix_of(c.sent)", "c.received==c.sent"),
    ("treat_partial_peer_input_as_ready", "receiver_distinction",
     "c.received==effects::frame(second@) && peer", "c.received.is_prefix_of(effects::frame(second@)) && peer"),
    ("gate_peer_on_service_flush", "receiver_distinction",
     "c.received==effects::frame(second@) && peer", "c.service_ok && c.received==effects::frame(second@) && peer"),
    ("allow_shifted_delivery_for_second_host", "same_host_and_route",
     "b.received==b.sent.take(forward(b.calls) as int)", "b.received.is_prefix_of(b.sent)"),
    ("classify_full_failed_write_as_success", "failed_write_cut",
     "sent:prefix,service_ok:false,received:prefix.take(received)", "sent:prefix,service_ok:sent==52,received:prefix.take(received)"),
    ("condition_factorization_on_private_raw_reply", "synchronous_factorization",
     "legal(a) && legal(b) && side(a)==side(b)\n        ==> keys", "legal(a) && legal(b) && side(a)==side(b) && a.raw==b.raw\n        ==> keys"),
)


def game_digest():
    metadata, source = membership.entities()
    clean = re.sub(r"\(\*.*?\*\)", "", source, flags=re.S)
    compact = "".join(clean.split())
    one_use = "".join(membership.CLAIM.split())
    ports = re.findall(r"(?:in|out)\(c_\w+", compact[compact.index(one_use):].split("((!i_Nrs", 1)[0])
    if ports != ["in(c_init2resp_recv", "out(c_resp2init_send", "out(c_resp2init_send"]:
        raise ValueError("different synchronous issued responder port sequence")
    start = compact.index(one_use)
    publish = "packet_frame(packet_join(G_to_bitstring(E_r_pub_sent),payload2_enc))"
    branch = ("ifnot(honest_session_r)thenout(c_resp2init_send,(E_r_pub_sent,payload2_enc,Leak(T_r_recv,T_r_send),"
              + publish + "))elseout(c_resp2init_send,(E_r_pub_sent,payload2_enc,Ok," + publish + "));")
    order = [one_use, "lethonest_session_r:bool=", "letprocess1succ(", "letprepare2succ(", branch]
    end = compact.index(branch, start) + len(branch)
    responder = compact[start:end]
    if any(responder.count(token) != 1 for token in order) or [responder.index(t) for t in order] != sorted(responder.index(t) for t in order):
        raise ValueError("different one-use, authentication or release cut in the issued game")
    return metadata["game_sha256"]


def reject(work, article, flags, label, method, old, new):
    if article.count(old) != 1:
        raise ValueError("ambiguous change " + label)
    directory = work / label
    directory.mkdir()
    path = directory / ARTICLE.name
    changed = article.replace(old, new)
    path.write_text(changed)
    start = re.search(r"^pub (?:proof )?fn " + method + r"\b", changed, re.M)
    stop = re.search(r"^pub (?:open spec |proof )?fn ", changed[start.end():], re.M)
    lo = changed.count("\n", 0, start.start()) + 1
    hi = changed.count("\n", 0, start.end() + stop.start()) + 1 if stop else len(changed.splitlines()) + 1
    code, log = base.checked([*flags, "--verify-root", "--verify-function", method, path], directory)
    locations = re.findall(r"^error: (?:postcondition not satisfied|precondition not satisfied|assertion failed)"
                           r"\n\s*--> [^\n]*issued_delivery_cut\.rs:(\d+):\d+", log, re.M)
    if (not code or not any(lo <= int(n) < hi for n in locations)
            or not re.search(r"^verification results:: 0 verified, 1 errors? \(partial verification with `--verify-\*`\)$", log, re.M)
            or re.search(r"timeout|timed out|resource limit|rlimit|error\[E", log, re.I)):
        raise ValueError("different semantic rejection for " + label + "\n" + log)
    return label


def check_article(work, exports, verus):
    flags = dispatch.previous.returned.parent.tools.verify_flags(verus, exports, CRATE, DEPENDENCIES)
    count = base.strict([*flags, "--no-cheating", ARTICLE], work)
    if count != 9:
        raise ValueError("different number of checked delivery obligations")
    source = ARTICLE.read_text()
    controls = [reject(work, source, flags, *item) for item in CONTROLS]
    return count, sorted(controls)


def replay(work, weights):
    archive = receipt(PARENT, PIN)
    game = game_digest()
    _, entries = dispatch.stage(work)
    if dispatch.registered.certified.digests(entries) != archive["verified_trees_sha256"]:
        raise ValueError("different classified dispatch source")
    verus, _ = dispatch.previous.tools_and_checkpoint(work, weights, archive)
    imports = {n: entries[n] for n in DEPENDENCIES}
    counts = dispatch.previous.returned.verify(work, imports, verus, {n: archive["verified"][n] for n in imports})
    count, controls = check_article(work, work / "exports", verus)
    return {"parent_sha256": PIN, "issued_game_sha256": game, "verified_dependencies": counts,
            "verified_cut_methods": count, "rejected_changes": controls, "tool_sha256": archive["tools_sha256"],
            "article_sha256": base.sha(ARTICLE), "checker_sha256": base.sha(Path(__file__))}


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--weights", required=True, type=Path, help="public checkpoint pinned by the classified dispatch")
    args.add_argument("--work", type=Path, help="retain a fresh directory with the six imported crates and controls")
    options = args.parse_args()
    if options.work:
        options.work.mkdir()
        data = replay(options.work.resolve(), options.weights.resolve())
    else:
        with tempfile.TemporaryDirectory() as tmp:
            data = replay(Path(tmp), options.weights.resolve())
    print(json.dumps(data, sort_keys=True, indent=2))
