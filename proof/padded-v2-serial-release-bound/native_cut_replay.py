"""Replay a protected native cutoff and its exact attachment-scope endorsement."""
import argparse
import json
from pathlib import Path
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
SOURCE = runpy.run_path(str(HERE / "signed_witness.py"))
FORMAT = "fv-zdr/padded-v2-native-typed-cut-replay/v1"
HEADER_FORMAT = "fv-zdr/padded-v2-native-header-cut-replay/v1"
HEADER_ADAPTER = ("padded-native-v2-header-return/header.py", "verified_header")
PURPOSE = "fv-zdr/padded-v2-native-attachment-cut-endorsement/v1"
ADAPTERS = {
    "returned_response": ("padded-native-v2-signed-return-cut/verified.py", "verified_cut"),
    "terminal_receive": ("padded-native-v2-signed-terminal-cut/verify_terminal.py", "verified_terminal"),
    "pending_receive": ("padded-native-v2-signed-pending-cut/verify_pending.py", "verified_pending"),
}
PENDING_PINS = ("response_frame_sha256", "timing_evidence_sha256", "timing_signature_sha256",
                "expected_timing_source_sha256")


def read_pin(directory, pin, limit, pricing, regular_file):
    pricing.hash_pin(pin, "protected native input")
    with regular_file(directory / pin) as stream:
        data = stream.read(limit + 1)
    if len(data) > limit or pricing.digest(data) != pin:
        raise ValueError("protected native input differs from its selected bytes")
    return data


def binding_statement(scope, replay, cut_pin, canonical):
    return canonical({
        "purpose": PURPOSE,
        **({"replay_format": HEADER_FORMAT} if replay["format"] == HEADER_FORMAT else {}),
        "context": scope,
        "kind": replay["kind"],
        "route_witness_sha256": replay["route_witness_sha256"],
        "current_request": replay["current_request"],
        "current_lane": replay["current_lane"],
        "typed_cut_sha256": cut_pin,
        **{pin: replay[pin] for pin in PENDING_PINS if pin in replay},
    })


def verify(request, directory, pricing, regular_file):
    pricing.fields(request, ("scope", "typed_cut_sha256", "native_replay_sha256"), "native cutoff verification")
    data = read_pin(directory, request["native_replay_sha256"], 65_536, pricing, regular_file)
    replay = json.loads(data, object_pairs_hook=pricing.unique)
    kind = replay.get("kind") if type(replay) is dict else None
    if type(kind) is not str or kind not in ADAPTERS:
        raise ValueError("unexpected native cutoff kind")
    extra = PENDING_PINS if kind == "pending_receive" else ()
    pricing.fields(replay, ("format", "kind", "route_witness_sha256", "current_request", "current_lane",
                            "scope_signature_sha256", *extra), "protected native cutoff replay")
    header = replay["format"] == HEADER_FORMAT and kind == "returned_response"
    if replay["format"] != FORMAT and not header:
        raise ValueError("unexpected native cutoff kind")
    route = json.loads(read_pin(directory, replay["route_witness_sha256"], 65_536, pricing, regular_file),
                       object_pairs_hook=pricing.unique)
    selected = request["typed_cut_sha256"]
    pricing.hash_pin(selected, "original typed cut")
    adapter, entry = HEADER_ADAPTER if header else ADAPTERS[kind]

    def inspect(work, qualifier, identities, paths, receipt):
        signature = work / "native-cut-scope.sig"
        signature.write_bytes(read_pin(directory, replay["scope_signature_sha256"],
            qualifier["BASE"]["SIGNATURE_LIMIT"], pricing, regular_file))
        canonical = qualifier["GATE"].canonical
        statement = binding_statement(request["scope"], replay, selected, canonical)
        signature_pin = qualifier["signed_snapshot"](work, "native-cut-scope.json", statement,
                                                      signature, paths["observer_key"])
        if header and {"authorized_pending", "authorized_return", "response_frame"} & paths.keys():
            raise ValueError("header cut requires an ordinary signed stop")
        source = runpy.run_path(str(PROOF / adapter))
        pending = {}
        if kind == "pending_receive":
            for role, limit in (("response_frame", 61_474), ("timing_evidence", source["TIMING_LIMIT"]),
                                ("timing_signature", qualifier["BASE"]["SIGNATURE_LIMIT"])):
                path = work / ("native-cut-" + role)
                path.write_bytes(read_pin(directory, replay[role + "_sha256"], limit, pricing, regular_file))
                pending[role] = path
            pending["expected_timing_source_sha256"] = replay["expected_timing_source_sha256"]
        project = source[entry]
        projection = project(**identities, **paths, current_request=replay["current_request"],
                             current_lane=replay["current_lane"], **pending)
        if kind == "pending_receive" and (projection["operation"] != "verified_original_pending_receive"
                                          or projection["pending_observation"] is None):
            raise ValueError("admission alone provides no original pending observation")
        if projection["statement_sha256"] != receipt["statement_sha256"]:
            raise ValueError("typed cutoff comes from another signed route stop")
        if pricing.digest(canonical(projection)) != selected:
            raise ValueError("replayed native cutoff differs from the selected typed evidence")
        return {"kind": kind, "operation": entry if header else projection["operation"], "typed_cut_sha256": selected,
                "route_witness_sha256": replay["route_witness_sha256"],
                "route_statement_sha256": receipt["statement_sha256"],
                "scope_signature_sha256": signature_pin, "scope_statement_sha256": pricing.digest(statement)}

    stopped = SOURCE["verify"](route, directory, pricing, regular_file, inspect_cut=inspect)
    return stopped["verified_cut"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("evidence_directory", type=Path)
    args = parser.parse_args()
    evidence = runpy.run_path(str(PROOF / "padded-v2-pricing-evidence/check.py"))
    pricing = evidence["pricing_module"]()
    try:
        request = json.load(sys.stdin, object_pairs_hook=pricing.unique)
        print(json.dumps(verify(request, args.evidence_directory, pricing, evidence["regular_file"])))
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as error:
        parser.exit(1, str(error) + "\n")
