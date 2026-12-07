#!/usr/bin/env python3
"""Check the captured client and service capabilities against paired Noise traffic slots."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
STAGE = runpy.run_path(str(HERE / "stage.py"))
OWNED = STAGE["OWNED"]
TRAFFIC = STAGE["TRAFFIC"]
RUNNER = runpy.run_path(str(HERE.parent / "offer-qualification/check.py"))
OWNED_STAGE = runpy.run_path(str(OWNED / "stage.py"))
CONTROLS = (
    (
        "associate the response receiver with the wrong handshake slot",
        "owned_noise_exchange",
        "completed",
        "client.receive_key()==pair.client().receive_key()",
        "client.receive_key()==pair.client().send_key()",
    ),
    (
        "use request bytes for the client response-open premise",
        "owned_noise_exchange",
        "completed",
        "traffic::receiving(client,response)",
        "traffic::receiving(client,request)",
    ),
    (
        "detach the actual service channel from the exact-pair specialization",
        "owned_noise_exchange",
        "exact",
        "s.data().e.transport==pair.server()",
        "true",
    ),
    (
        "discard receive stability in the decision-snapshot authorization",
        "monitored_client_session",
        "authorize_at_decision",
        "&& crate::traffic::unchanged(send,t)\n        && #[trigger] t.incoming(encrypted_response)==Some(response)",
        "&& #[trigger] t.incoming(encrypted_response)==Some(response)",
    ),
)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def tree(lib):
    return {
        str(p.relative_to(lib.parent)): sha(p) for p in sorted(lib.parent.rglob("*.rs"))
    }


def stage(work):
    return STAGE["stage"](work)[0]


def controls(lib, work, flags):
    results = {}
    for label, module, fn, old, new in CONTROLS:
        path = lib.with_name(module + ".rs")
        original = path.read_text()
        if fn == "authorize_at_decision":
            before = OWNED_STAGE["function"](
                original, "pub fn authorize_at_decision<'a,"
            )
            after = RUNNER["once"](before, old, new)
            if OWNED_STAGE["normalized"](before) != OWNED_STAGE["normalized"](after):
                raise ValueError("receive-witness control changed executable Rust")
            changed = RUNNER["once"](original, before, after)
        else:
            changed = RUNNER["once"](original, old, new)
        path.write_text(changed)
        try:
            status, log = RUNNER["capture"](
                [
                    *flags,
                    "--verify-only-module",
                    module,
                    "--verify-function",
                    "*" + fn,
                    lib,
                ],
                work,
                ok=False,
            )
        finally:
            path.write_text(original)
        errors = sorted(
            set(
                re.findall(
                    r"^error: (assertion failed|precondition not satisfied|postcondition not satisfied)$",
                    log,
                    re.M,
                )
            )
        )
        if (
            not status
            or not errors
            or module + ".rs:" not in log
            or re.search(r"rlimit|resource limit|timed out|timeout|error\[E", log, re.I)
            or not re.search(
                r"verification results:: \d+ verified, [1-9]\d* errors?", log
            )
        ):
            raise ValueError("unexpected semantic control " + label + "\n" + log)
        results[label] = {"function": module + "::" + fn, "errors": errors}
    return results


def qualify(verus, work):
    lib, erased = STAGE["stage"](work)
    known = json.loads((OWNED / "evidence.json").read_bytes())["tools_sha256"]
    for name, pin in known.items():
        if sha(verus.parent / name) != pin:
            raise ValueError("different pinned verifier " + name)
    flags = [
        verus,
        "--crate-type",
        "lib",
        "--num-threads",
        "1",
        "--rlimit",
        "60",
        "--triggers-mode",
        "silent",
    ]
    rejected = controls(lib, work, flags)
    count = RUNNER["strict"]([*flags, "--no-cheating", lib], work)
    return dict(
        strict_verus_obligations=count,
        verus_threads=1,
        tools_sha256=known,
        semantic_controls=rejected,
        source_binding_sha256=erased,
        staged_modules_sha256=tree(lib),
    )


def parents():
    pins = json.loads((HERE / "parents.json").read_bytes())
    required = {
        str((directory / "evidence.json").relative_to(ROOT))
        for directory in (OWNED, TRAFFIC)
    }
    if set(pins) != required:
        raise ValueError("incomplete direct parent pins")
    receipts = {}
    for path, value in pins.items():
        file = ROOT / path
        if sha(file) != value:
            raise ValueError("different parent " + path)
        evidence = json.loads(file.read_bytes())
        for name, pin in (
            evidence["inputs_sha256"] | evidence["parents_sha256"]
        ).items():
            if sha(ROOT / name) != pin:
                raise ValueError("different predecessor input " + name)
        receipts[file.parent.name] = evidence
    return pins, receipts


def exact_extension(owned, joined, traffic):
    # Each integrated source must either remain identical or be an explicit,
    # reviewed delta. Check all other files against the frozen owner stage.
    allowed = {
        "noise_nk.rs",
        "composition.rs",
        "freshness.rs",
        "client.rs",
        "effects.rs",
        "attested_client_session.rs",
        "monitored_client_session.rs",
        "lib.rs",
    }
    added = {
        "source_transport_handoff.rs",
        "traffic.rs",
        "traffic_application.rs",
        "owned_noise_exchange.rs",
    }
    before = tree(owned)
    after = tree(joined)
    if set(after) != set(before) | added:
        raise ValueError("unexpected integrated source inventory")
    changed = {name for name in before if before[name] != after[name]}
    if changed != allowed:
        raise ValueError("unexpected change to frozen endpoint stages " + repr(changed))
    shared = {
        "noise_nk.rs",
        "composition.rs",
        "freshness.rs",
        "source_transport_handoff.rs",
        "traffic.rs",
        "traffic_application.rs",
        "duplex_response.rs",
    }
    for name in shared:
        if sha(traffic.with_name(name)) != after[name]:
            raise ValueError("changed arithmetic parent article " + name)
    for filename, clause in (
        (
            "client.rs",
            "\n                && crate::traffic::unchanged(self.transport(),a.transport())",
        ),
        (
            "effects.rs",
            "\n                && crate::traffic::unchanged(session.transport(),after)",
        ),
        (
            "attested_client_session.rs",
            "\n    &&& crate::traffic::unchanged(start,next)",
        ),
    ):
        new = joined.with_name(filename).read_text()
        if filename == "attested_client_session.rs":
            new = RUNNER["once"](
                new,
                "&& crate::traffic::unchanged(send,t)\n        && #[trigger]",
                "&& #[trigger]",
            )
        if RUNNER["once"](new, clause, "") != owned.with_name(filename).read_text():
            raise ValueError("unexpected executable or proof edit " + filename)
    text = joined.with_name("monitored_client_session.rs").read_text()
    needle = "&& crate::traffic::unchanged(send,t)\n        && #[trigger] t.incoming(encrypted_response)==Some(response)"
    if (
        text.count(needle) != 2
        or text.replace(
            needle, "&& #[trigger] t.incoming(encrypted_response)==Some(response)"
        )
        != owned.with_name("monitored_client_session.rs").read_text()
    ):
        raise ValueError("unexpected monitored authorization edit")
    delta = joined.read_text().removeprefix(owned.read_text())
    if delta.count("pub mod ") != 4 or not all(
        "pub mod " + n[:-3] + ";" in delta for n in added
    ):
        raise ValueError("unexpected module registration")
    return {
        name: after[name]
        for name in sorted(shared | {"owned_duplex_session.rs", "owned_decision.rs"})
    }


def freeze(qualified, work):
    pins, res = parents()
    owned, _ = OWNED_STAGE["stage"](work / "original_owners")
    if tree(owned) != res[OWNED.name]["staged_modules_sha256"]:
        raise ValueError("different owned endpoint stage")
    traffic = runpy.run_path(str(TRAFFIC / "stage.py"))["stage"](work / "arithmetic")
    if tree(traffic) != res[TRAFFIC.name]["staged_modules_sha256"]:
        raise ValueError("different traffic arithmetic stage")
    joined, erased = STAGE["stage"](work / "combined")
    if (
        tree(joined) != qualified["staged_modules_sha256"]
        or erased != qualified["source_binding_sha256"]
    ):
        raise ValueError("proof receipt does not match fresh source stage")
    overlap = exact_extension(owned, joined, traffic)
    files = [
        p
        for p in HERE.iterdir()
        if p.suffix in {".rs", ".py", ".md"} or p.name == "parents.json"
    ]
    files += [
        OWNED / "stage.py",
        OWNED / "session.rs",
        TRAFFIC / "stage.py",
        TRAFFIC / "traffic.rs",
        TRAFFIC / "pair.rs",
        HERE.parent / "offer-qualification/check.py",
        HERE.parent / "offer-verifier-queries/erasure.py",
    ]
    return {
        "schema": 1,
        **qualified,
        "parents_sha256": pins,
        "shared_articles_sha256": overlap,
        "inputs_sha256": {str(p.relative_to(ROOT)): sha(p) for p in files},
        "theorems": ["owned_noise_exchange::completed", "owned_noise_exchange::exact"],
        "client_producer": "owned_duplex_session::authorize",
        "service_producer": "owned_duplex_session::serve",
        "paired_state": "source_transport_handoff::Pair",
        "ciphertext_arithmetic": ["traffic::seal", "traffic::open"],
        "post_send_receive_law": "traffic::unchanged",
        "directional_compatibility_premises": 0,
        "local_slot_correspondences": 4,
        "exact_channel_specialization": True,
        "local_provider_interpretations": 4,
        "requires_relay_and_reached_digest_agreement": True,
        "issuer_decision_snapshot_retained": True,
        "at_decision_ownership_exceptions": 5,
    }


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS"))
    cli.add_argument("--check", action="store_true")
    args = cli.parse_args()
    if not args.verus:
        cli.error("source scripts/env.sh or pass --verus")
    with tempfile.TemporaryDirectory(prefix="owned-noise-exchange-") as tmp:
        base = Path(tmp)
        checked = qualify(args.verus.resolve(), base / "verify")
        out = freeze(checked, base / "bindings")
    encoded = json.dumps(out, sort_keys=True, indent=2) + "\n"
    if args.check and encoded != (HERE / "evidence.json").read_text():
        raise SystemExit("different owned Noise exchange receipt")
    print(encoded, end="")
