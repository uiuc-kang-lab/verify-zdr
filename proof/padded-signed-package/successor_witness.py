"""Review a parent archive or acquire and endorse a fresh trusted-client-host successor session."""
import argparse
from datetime import datetime, timezone
import os
import subprocess
from pathlib import Path
import sys
import tempfile

import successor_release

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "proof/padded-successor-nitro"))
import replay_returns as returns
import gate
import observe_client_session as observer
import padded_qualification as padded
import qualify_witnessed_session as witnessed
from qualify_offer import read_bounded, sha

PURPOSE = "fv-zdr/padded-v2-successor-independent-archival-review/v1"
ORIGIN = "development_parent_tcp_vsock_relay"
REVIEW = "independent_archived_session_reviewer"
LIVE = "fv-zdr/padded-v2-successor-trusted-host-witness/v1"
COLLECTION = "fv-zdr/successor-trusted-host-collection/v1"


def snapshot(directory, dest, trusted=False, x86_archive=False):
    limits = {"public-frames.bin": padded.MAX_CAPTURE, "socket-returns.json": 160 * returns.MAX_CALLS + 1024,
              "summary.json": 64_000, "policy.json": 4096}
    if trusted:
        limits.update({"time-window.json": 4096, "collection.json": 16_384})
    if x86_archive:
        limits.update({"launch.json": 16_384, "result.json": 64_000})
    dest.mkdir(mode=0o700)
    for name, limit in limits.items():
        (dest / name).write_bytes(read_bounded(directory / name, limit))


def evidence(directory, selected, verifier, verifier_pin):
    archive = returns.validate(directory)
    summary = returns.parse((directory / "summary.json").read_bytes())
    policy = (directory / "policy.json").read_bytes()
    assets = selected["artifacts"]
    if (summary["purpose"] != "unsigned development session" or archive["actor"] != ORIGIN
            or summary["image_sha256"] != assets["eif"]["sha256"]
            or summary["client_sha256"] != assets["client"]["sha256"]
            or assets["policy"] != {"bytes": len(policy), "sha256": sha(policy)}):
        raise ValueError("observed session roles or artifacts differ from the successor selection")
    if (type(summary["enclave_cid"]) is not int or not 4 <= summary["enclave_cid"] <= 2**32 - 2):
        raise ValueError("invalid observed guest address")
    first, low, high = checked_window(directory, assets, summary, policy, verifier, verifier_pin)
    return {"collector_role": ORIGIN, "observer_role": REVIEW, "observed_client": assets["client"],
            "selected_image": assets["eif"], "observed_policy": assets["policy"],
            "capture_files_sha256": archive["files_sha256"], "guest_cid": summary["enclave_cid"],
            "calls_and_public_bytes_sha256": archive["calls_and_public_bytes_sha256"],
            "total_calls": archive["total_calls"], "offer_ready_at": low, "first_flight_at": high,
            "approved_offer_at_window_start": first, "checked_clock_seconds": high - low + 1}


def x86_archive_review(directory, selected, verifier, verifier_pin):
    import x86_inputs
    import collect_successor_session as collector

    session = x86_inputs.evidence("session-evidence.json")
    files = {p.name: sha(p.read_bytes()) for p in directory.iterdir()}
    if files != session["archive_sha256"]:
        raise ValueError("capture differs from the witnessed x86 archive")
    assets = selected["artifacts"]
    policy = (directory / "policy.json").read_bytes()
    summary = returns.parse((directory / "summary.json").read_bytes())
    if (assets["eif"]["sha256"] != session["image_sha256"]
            or assets["policy"] != {"bytes": len(policy), "sha256": sha(policy)}
            or assets["client"]["sha256"] != summary["client_sha256"]):
        raise ValueError("x86 capture differs from the selected release")
    frames = returns.frames((directory / "public-frames.bin").read_bytes())
    log = collector.tcp_returns.replay(returns.parse((directory / "socket-returns.json").read_bytes()), frames)
    first, low, high = checked_window(directory, assets, summary, policy, verifier, verifier_pin)
    # The observer selects the verifier executable for its own architecture.
    approval = dict(session["approval"], verifier_sha256=verifier_pin)
    if (first != approval or [low, high] != session["accepted_window"]
            or log["total_calls"] != session["tcp_returns"]):
        raise ValueError("x86 offer or socket replay differs from the witnessed session")
    return {"collector_role": "x86_parent_tcp_observer_with_emulated_arm64_client", "observer_role": REVIEW,
            "observed_client": assets["client"], "selected_image": assets["eif"], "observed_policy": assets["policy"],
            "capture_files_sha256": files, "guest_cid": session["cid"], "launch_id": session["launch_id"],
            "signed_module_id": session["module_id"], "calls_and_public_bytes_sha256": log["calls_and_public_bytes_sha256"],
            "total_calls": log["total_calls"], "offer_ready_at": low, "first_flight_at": high,
            "approved_offer_at_window_start": first, "checked_clock_seconds": high - low + 1}


def checked_window(directory, assets, summary, policy, verifier, verifier_pin):
    packet = returns.frames((directory / "public-frames.bin").read_bytes())
    nonce, offer = (bytes.fromhex(packet[j]["wire_hex"])[4:] for j in (0, 1))
    low, high = (summary[name] for name in ("offer_observed_at", "first_flight_observed_at"))
    if not 0 <= low <= high < 2**64 or high - low > 330:
        raise ValueError("window exceeds Nitro offer freshness or clock bounds")
    # Every possible client verification second lies between the observed complete
    # offer and the observed client flight under this collector's clock assumption.
    first = None
    for second in range(low, high + 1):
        checked = padded.check_offer(policy, nonce, second, offer, assets["policy"]["sha256"], verifier_pin, verifier)
        if second == low:
            first = checked
    return first, low, high


def trusted_evidence(directory, selected, verifier, verifier_pin, endpoint):
    import collect_successor_session as collector
    read = lambda name: (directory / name).read_bytes()
    contract = returns.parse(read("collection.json"))
    summary = returns.parse(read("summary.json"))
    clock = returns.parse(read("time-window.json"))
    wire, policy = read("public-frames.bin"), read("policy.json")
    assets = selected["artifacts"]
    pins = {"client_sha256": assets["client"]["sha256"], "policy_sha256": sha(policy),
            "public_frames_sha256": sha(wire), "socket_returns_sha256": sha(read("socket-returns.json")),
            "summary_sha256": sha(read("summary.json")), "time_window_sha256": sha(read("time-window.json"))}
    allowed_collectors = {gate.digest(Path(collector.__file__))}
    # The original collector pinned the ARM service policy internally.
    if pins["policy_sha256"] == collector.ARM_POLICY_SHA:
        allowed_collectors.add("093ae3d015695e6a6e427ecb5207cda07896dfcefc4f693d197b83379426a4db")
    if (set(contract) != set(pins) | {"collector_sha256", "format", "relay_endpoint", "public_case", "helper_sources_sha256"}
            or contract.get("collector_sha256") not in allowed_collectors
            or contract.get("helper_sources_sha256") != collector.helper_sources_sha256()
            or any(contract.get(k) != v for k,v in pins.items()) or contract.get("format") != COLLECTION
            or contract.get("relay_endpoint") != endpoint or contract.get("public_case") != observer.PUBLIC_CASE
            or summary["client_sha256"] != pins["client_sha256"] or summary["policy_sha256"] != sha(policy)
            or assets["policy"] != {"bytes": len(policy), "sha256": sha(policy)}):
        raise ValueError("trusted capture differs from the selected collector, endpoint, client, policy or trace")
    packets = returns.frames(wire)
    archive = collector.tcp_returns.replay(returns.parse(read("socket-returns.json")), packets)
    observed = {p["phase"]:sum(p["payload_recv_returns"]) for p in archive["phases"]}
    if (summary["purpose"] != "trusted-host TCP collection" or summary["completed"] is not True or
            summary["reference_answer_matches"] is not True or summary["receipt_matches_observed_response"] is not True or
            summary["stage"] != "complete" or type(summary["client_exit"]) is not int or summary["client_exit"] != 0 or
            summary["observed_payload_bytes"] != observed):
        raise ValueError("trusted session did not complete the selected public case")
    start, end = (datetime.fromisoformat(clock[k]) for k in ("start", "end"))
    low, high = summary["offer_observed_at"], summary["first_flight_observed_at"]
    if (start.utcoffset() != timezone.utc.utcoffset(start) or end.utcoffset() != timezone.utc.utcoffset(end)
            or type(low) is not int or type(high) is not int or start > end
            or not int(start.timestamp()) <= low <= high <= int(end.timestamp())):
        raise ValueError("trusted capture has inconsistent clock observations")
    first, low, high = checked_window(directory, assets, summary, policy, verifier, verifier_pin)
    return {"collector_role": "trusted_client_host_tcp_observer", "observer_role": "fresh_session_collector",
            "relay_endpoint": endpoint, "collector_record_sha256": sha(read("collection.json")),
            "capture_files_sha256": {k:sha(read(k)) for k in
                                     ("public-frames.bin","socket-returns.json","summary.json","time-window.json","policy.json")},
            "observed_client": assets["client"], "observed_policy": assets["policy"],
            "selected_image": assets["eif"], "selected_relay": assets["relay"],
            "calls_and_public_bytes_sha256": archive["calls_and_public_bytes_sha256"],
            "total_calls": archive["total_calls"], "offer_ready_at": low, "first_flight_at": high,
            "approved_offer_at_window_start": first, "checked_clock_seconds": high-low+1}


def statement(selected, review, observer_pin, purpose=PURPOSE):
    return {"purpose": purpose, "release_signer_spki_der_sha256": selected["release_signer_spki_der_sha256"],
            "signed_release_sha256": selected["signed_release_sha256"], "observer_spki_der_sha256": observer_pin,
            "session_review": review}


def qualify(args):
    with tempfile.TemporaryDirectory(prefix="successor-review-") as tmp:
        work = Path(tmp)
        op, obs = work / "release.pub", work / "observer.pub"
        op_pin, op_components = witnessed.snapshot_public(args.verification_key, op)
        obs_pin, obs_components = witnessed.snapshot_public(args.observer_key, obs)
        if op_pin != args.expected_signer_spki or obs_pin != args.expected_observer_spki:
            raise ValueError("public key differs from independently selected SPKI")
        if op_components == obs_components:
            raise ValueError("release and observer have the same signing components")
        selected = successor_release.verify(args.eif, args.client, args.relay, args.policy, op,
                                           op_pin, args.expected_receipt_sha256, args.receipt, args.signature, args.service_arch)
        live = args.action in ("capture", "verify-capture")
        if args.action == "capture":
            import collect_successor_session as collector
            if witnessed.signing_identity(witnessed.public_der(args.observer_signing_key, private=True)) != obs_components:
                raise ValueError("signing key differs from the independently selected observer")
            client, policy = work / "client", work / "policy.json"
            for source, dest, role in ((args.client, client, "client"), (args.policy, policy, "policy")):
                asset = selected["artifacts"][role]
                data = read_bounded(source, asset["bytes"])
                if len(data) != asset["bytes"] or sha(data) != asset["sha256"]:
                    raise ValueError(f"selected {role} changed before capture")
                dest.write_bytes(data)
            client.chmod(0o500)
            if os.path.lexists(args.session):
                raise ValueError("fresh collection requires a new session directory")
            if os.path.lexists(args.witness):
                raise ValueError("witness output already exists")
            collector.collect(client, policy, args.relay_endpoint, work / "session", args.timeout, args.service_arch)
        else:
            snapshot(args.session, work / "session", trusted=live, x86_archive=not live and args.service_arch == "x86_64")
        common = (work / "session", selected, args.verifier, args.expected_verifier_sha256)
        if live:
            review = trusted_evidence(*common, args.relay_endpoint)
        elif args.service_arch == "x86_64":
            review = x86_archive_review(*common)
        else:
            review = evidence(*common)
        expected = statement(selected, review, obs_pin, LIVE if live else PURPOSE)
        if args.action == "prepare":
            return gate.canonical(expected)
        if args.action == "capture":
            raw = gate.canonical(expected)
            sig = subprocess.run(["openssl", "dgst", "-sha256", "-sign", args.observer_signing_key],
                                 input=raw, capture_output=True, check=True).stdout
            successor_release.verify_bytes(work, raw, sig, obs.read_bytes())
            # Publish a single canonical envelope atomically after replay and signature verification.
            envelope = gate.canonical({"statement": expected, "signature_hex": sig.hex()})
            snapshot(work / "session", args.session, trusted=True)
            successor_release.publish_new(args.witness, envelope)
            return gate.canonical({"operation": "captured_and_signed", "witness_sha256": sha(envelope),
                                   "statement_sha256": sha(raw)})
        if live:
            envelope = read_bounded(args.witness, 80_000)
            if sha(envelope) != args.expected_witness_sha256:
                raise ValueError("witness differs from the independently retained digest")
            parsed = returns.parse(envelope)
            if type(parsed) is not dict or set(parsed) != {"statement", "signature_hex"} or gate.canonical(parsed) != envelope:
                raise ValueError("noncanonical trusted witness envelope")
            raw = gate.canonical(parsed["statement"])
            sig = bytes.fromhex(parsed["signature_hex"])
            if not 0 < len(sig) <= 8192 or sig.hex() != parsed["signature_hex"] or raw != gate.canonical(expected):
                raise ValueError("witness differs from the replayed trusted-host collection")
            successor_release.verify_bytes(work, raw, sig, obs.read_bytes())
            return gate.canonical({"operation": "verified_trusted_host_collection", "witness_sha256": sha(envelope),
                                   "statement": expected})
        data = read_bounded(args.observer_statement, 64_000)
        if sha(data) != args.expected_statement_sha256 or data != gate.canonical(expected):
            raise ValueError("observer statement differs from independent selection or replayed session")
        # Verify on immutable copies of both the statement and public signing key.
        signer = successor_release.verify_bytes(work, data, read_bounded(args.observer_signature, 8192), obs.read_bytes())
        if signer != obs_pin:
            raise ValueError("observer signature key differs from pinned reviewer")
        return gate.canonical({"operation": "verified_independent_archival_review",
                               "statement_sha256": sha(data), "review": expected,
                               "independent_live_collection_verified": False})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="action", required=True)
    for action in ("prepare", "verify", "capture", "verify-capture"):
        cli = actions.add_parser(action)
        cli.add_argument("--service-arch", choices=("arm64", "x86_64"), default="arm64")
        for name in ("eif", "client", "relay", "policy", "verification-key", "receipt", "signature",
                     "observer-key", "session", "verifier"):
            cli.add_argument("--" + name, required=True, type=Path)
        for name in ("expected-signer-spki", "expected-receipt-sha256", "expected-observer-spki",
                     "expected-verifier-sha256"):
            cli.add_argument("--" + name, required=True)
        if action in ("capture", "verify-capture"):
            cli.add_argument("--relay-endpoint", required=True)
            cli.add_argument("--witness", required=True, type=Path)
        if action == "capture":
            cli.add_argument("--observer-signing-key", required=True, type=Path)
            cli.add_argument("--timeout", type=float, default=240)
        if action == "verify-capture":
            cli.add_argument("--expected-witness-sha256", required=True)
        if action == "verify":
            cli.add_argument("--observer-statement", required=True, type=Path)
            cli.add_argument("--observer-signature", required=True, type=Path)
            cli.add_argument("--expected-statement-sha256", required=True)
    try:
        sys.stdout.buffer.write(qualify(parser.parse_args()))
    except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as error:
        parser.exit(1, str(error) + "\n")


if __name__ == "__main__":
    main()
