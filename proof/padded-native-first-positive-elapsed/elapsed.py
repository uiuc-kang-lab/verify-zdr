"""Derive the original first-positive deadline observation from a signed serial route."""
import argparse
import json
import os
from pathlib import Path
import runpy
import subprocess

PROOF = Path(__file__).resolve().parents[1]
RELEASE = PROOF / "padded-v2-serial-release-bound"
CUT = runpy.run_path(str(RELEASE / "native_cut_replay.py"))
EVIDENCE = runpy.run_path(str(PROOF / "padded-v2-pricing-evidence/check.py"))
PROJECT = runpy.run_path(str(PROOF / "padded-native-v2-serial-stop-projection/verify.py"))
ORIGINAL = PROJECT["ORIGINAL"]
TCP = PROJECT["TCP"]
PRICING = EVIDENCE["pricing_module"]()
REGULAR_FILE = EVIDENCE["regular_file"]
FORMAT = "fv-zdr/padded-v2-native-first-positive-elapsed/v1"
PROMPT_INGRESS_FORMAT = "fv-zdr/padded-v2-native-first-positive-elapsed/v2"
REQUEST = ORIGINAL["NAMES"].index("request")
RESPONSE = ORIGINAL["NAMES"].index("response")


def sampled_call(ordinal, logged):
    leg, method, demand, count, before, after = logged
    return {"ordinal": ordinal, "leg": leg, "method": method, "demand": demand, "returned_count": count,
            "wrapper_ns": [before, after]}


def prior_prompt_ingress(first_request_receive, observations):
    status = "request_receive_unreached"
    accepted = received = None
    if first_request_receive is not None:
        notice = next((row for row in observations if row["event"] == "prompt"), None)
        status = "notice_unobserved"
        if notice is not None:
            # The receipt sample follows decoding, so only a strictly earlier
            # reading certifies prior consumption.
            sampled = notice["received_ns"]
            before = first_request_receive["wrapper_ns"][0]
            if sampled < before:
                status = "consumed_before_entry"
                accepted, received = notice["accepted"], sampled
            elif sampled == before:
                status = "receipt_sample_tied_with_entry"
            else:
                status = "receipt_sample_after_entry"
    return {"status": status, "first_request_receive": first_request_receive,
            "prior_accepted": accepted, "prior_received_ns": received}


def elapsed_at_qualified_prefix(sockets, capture, reached, challenge, *, prompt_ingress=False):
    """Use only committed returns in an already authenticated and qualified prefix."""
    serial = capture["serial"]
    returned = [] if serial is None else serial["returned"][:reached["returned_calls"]]
    cut = reached["stop_bracket_ns"][0]
    cursor = ORIGINAL["Cursor"](None if challenge is None else bytes.fromhex(challenge))
    request_receive = request_send = response_receive = None
    for ordinal, (logged, row) in enumerate(zip(sockets["calls"], returned, strict=True)):
        phase = cursor.phase
        before_is_header = cursor.size is None
        leg, method, _, _, before, _ = logged
        part = bytes.fromhex(row["transferred_hex"])
        cursor.returned(*logged[:3], part, before)
        if prompt_ingress and request_receive is None and phase == REQUEST and (leg, method) == (TCP.CLIENT, "recv"):
            request_receive = sampled_call(ordinal, logged)
        if phase == REQUEST and cursor.phase == RESPONSE:
            if (leg, method) != (TCP.RELAY, "send") or not part:
                raise ValueError("the last request transfer is not the original upstream send")
            request_send = sampled_call(ordinal, logged)
        if phase == RESPONSE and (leg, method) == (TCP.RELAY, "recv") and part and response_receive is None:
            if request_send is None or not before_is_header:
                raise ValueError("a positive response lacks its original request and header frontier")
            response_receive = sampled_call(ordinal, logged)

    samples = {"request_send": request_send, "first_positive_receive": response_receive,
               "observed_elapsed_interval_ns": {"earliest": None, "latest": None},
               "receive_completion_since_request_sample_ns": None}
    if prompt_ingress:
        samples["prompt_ingress"] = prior_prompt_ingress(request_receive, capture["observations"])
    if response_receive is None:
        return {"observation": "stopped_without_positive_return", **samples}
    started = request_send["wrapper_ns"][1]
    before, after = response_receive["wrapper_ns"]
    if not started <= before <= after <= cut:
        raise ValueError("the first positive receive lies outside the original elapsed clock sequence")
    elapsed = after - started
    return {
        **samples,
        "observation": "returned_first_positive",
        "observed_elapsed_interval_ns": {"earliest": elapsed, "latest": elapsed},
        "receive_completion_since_request_sample_ns": {"earliest": before - started, "latest": elapsed},
    }


def read_qualified_bytes(path, limit, digest, base):
    raw = base["read_bounded"](path, limit)
    if base["sha"](raw) != digest:
        raise ValueError("the stopped snapshot differs from signed evidence")
    return PROJECT["decode"](raw, limit)


def verify(directory, route_pin, address, *, prompt_ingress=False):
    """Replay the scoped signatures and derive elapsed samples on the selected original socket."""
    if not PROJECT["uint64"](address):
        raise ValueError("expected an independently selected enrolled socket address")
    raw = CUT["read_pin"](directory, route_pin, 65_536, PRICING, REGULAR_FILE)
    document = json.loads(raw, object_pairs_hook=PRICING.unique)

    def inspect(_work, qualifier, identities, paths, receipt):
        if identities["address"] != address:
            raise ValueError("the signed route belongs to a different selected socket")
        evidence = receipt["statement"]["stopped_evidence"]
        reached = evidence["projection"]
        base = qualifier["BASE"]
        capture = read_qualified_bytes(paths["serial_capture"], qualifier["SERIAL_LIMIT"],
                                       evidence["capture_sha256"], base)
        sockets = read_qualified_bytes(paths["socket_returns"], qualifier["OLD"]["SOCKET_LIMIT"],
                                       evidence["socket_returns_sha256"], base)
        result = elapsed_at_qualified_prefix(sockets, capture, reached, evidence["challenge"],
                                             prompt_ingress=prompt_ingress)
        return {
            "format": PROMPT_INGRESS_FORMAT if prompt_ingress else FORMAT,
            "route_witness_sha256": route_pin,
            "route_statement_sha256": receipt["statement_sha256"],
            "socket_returns_sha256": evidence["socket_returns_sha256"],
            "enrollment": receipt["statement"]["authorized_installation"]["enrollment"],
            "clock": PROJECT["CLOCK"],
            "sealing_bracket_ns": reached["stop_bracket_ns"],
            "gate_ending": reached["ending"],
            "admitted_callback": reached["admitted_callback"],
            **result,
        }

    return CUT["SOURCE"]["verify"](document, directory, PRICING, REGULAR_FILE, inspect_cut=inspect)["verified_cut"]


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("evidence_directory", type=Path)
    cli.add_argument("route_witness_sha256")
    cli.add_argument("--address", required=True, type=int, help="independently selected enrolled socket")
    cli.add_argument("--prompt-ingress", action="store_true", help="include protected prior prompt ingress ordering")
    cli.add_argument("--output", required=True, type=Path, help="new protected output file")
    args = cli.parse_args()
    try:
        result = verify(args.evidence_directory, args.route_witness_sha256, args.address,
                        prompt_ingress=args.prompt_ingress)
        fd = os.open(args.output, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC, 0o600)
        with os.fdopen(fd, "wb") as stream:
            stream.write(PRICING.canonical(result))
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as error:
        cli.exit(1, str(error) + "\n")
