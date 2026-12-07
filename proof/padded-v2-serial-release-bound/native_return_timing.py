"""Replay a guarded native return as a source for an exact original ticket."""
import argparse
import json
from pathlib import Path
import runpy
import subprocess

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
CUT = runpy.run_path(str(HERE / "native_cut_replay.py"))
FORMAT = "fv-zdr/padded-v2-native-original-return-timing/v1"
HEADER_FORMAT = "fv-zdr/padded-v2-public-header-return-timing/v1"
HEADER = PROOF / CUT["HEADER_ADAPTER"][0]
ACTION = "fv-zdr/padded-v2-packet-receive-action/v1"
PUBLIC = "fv-zdr/padded-v2-committed-receive-public/v1"
REPLY = "fv-zdr/padded-v2-committed-receive-reply/v1"
CLOCK = "fv-zdr/padded-v2-original-native-cut-clock/v1"


def observation_records(route_pin, projection):
    if projection.get("format") == "fv-zdr/padded-v2-public-header-return/v1":
        request = projection["request"]
        observation = {"request": {"address": request["address"], "ordinal": request["ordinal"],
                                   "call": "RelayReceive", "demand": request["demand"]},
                       "entry_ns": projection["wrapper_before_ns"], "sample_ns": projection["stop_bracket_ns"][0],
                       "returned": {"after_ns": projection["wrapper_after_ns"], "bytes": projection["returned_hex"]}}
        packet = {"ticket": projection["before"]["ticket"], "cut": projection["before"]["have"],
                  "demand": request["demand"], "returned": {"kind": "bytes" if projection["returned_hex"] else "eof",
                                                            "bytes_hex": projection["returned_hex"]}}
    else:
        observation = projection["stopped"]["response"]
        physical = projection["physical"]
        packet = {"ticket": projection["model_lane"]["before"]["ticket"], "cut": physical["cut"],
                  "demand": physical["demand"], "returned": {"kind": physical["kind"], "bytes_hex": physical["bytes"]}}
    public = {"format": PUBLIC, "timing": observation, "packet_receive": packet}
    complete = {"format": REPLY, "host": public, "environment": []}
    clock = {"format": CLOCK, "clock": "original-observer-monotonic-elapsed-ns",
             "route_witness_sha256": route_pin, "route_statement_sha256": projection["statement_sha256"]}
    return public, complete, clock


def reconstruct(route_pin, directory, pricing, regular_file, *, selection=None):
    raw = CUT["read_pin"](directory, route_pin, 65_536, pricing, regular_file)
    route = json.loads(raw, object_pairs_hook=pricing.unique)

    def inspect(work, qualifier, identities, paths, receipt):
        adapter, entry = CUT["ADAPTERS"]["returned_response"]
        header = selection is not None and selection["format"] == HEADER_FORMAT
        if header:
            adapter, entry = CUT["HEADER_ADAPTER"]
            if {"authorized_pending", "authorized_return", "response_frame"} & paths.keys():
                raise ValueError("header timing requires an ordinary signed stop")
        elif not {"authorized_return", "response_frame"} <= paths.keys():
            raise ValueError("native timing needs a committed return and response frame")
        descriptor = selection
        if descriptor is None:
            stopped = receipt["statement"]["stopped_evidence"]
            geometry = stopped["returned_response"]["geometry"]
            descriptor = {"format": FORMAT, "route_witness_sha256": route_pin,
                          "current_request": stopped["authorized_return_request"],
                          "current_lane": {"ticket": geometry["ticket"], "have": geometry["before_have"], "closed": False}}
        projection = runpy.run_path(str(PROOF / adapter))[entry](**identities, **paths,
            current_request=descriptor["current_request"], current_lane=descriptor["current_lane"])
        if (projection["statement_sha256"] != receipt["statement_sha256"]
                or (not header and projection["operation"] != "verified_committed_return_cut")):
            raise ValueError("native timing needs the original committed return")
        public, complete, clock = observation_records(route_pin, projection)
        artifacts = {"clock_sha256": pricing.canonical(clock),
                     "observation_sha256": qualifier["GATE"].canonical(projection),
                     "public_sha256": pricing.canonical(public),
                     "done_reply_sha256": pricing.canonical(complete)}
        observed = public["timing"]
        after = observed["returned"]["after_ns"]
        sample = {name: pricing.digest(value) for name, value in artifacts.items()}
        sample.update(pending_reply_sha256=None, sample_ns=observed["sample_ns"], earliest_ns=observed["entry_ns"],
                      latest_ns=after, returned_ns=after, ticket=public["packet_receive"]["ticket"])
        return {"descriptor": descriptor, "artifacts": artifacts, "sample": sample}

    return CUT["SOURCE"]["verify"](route, directory, pricing, regular_file, inspect_cut=inspect)["verified_cut"]


def validate_descriptor(descriptor, pricing):
    pricing.fields(descriptor, ("format", "route_witness_sha256", "current_request", "current_lane"),
                   "native original return timing descriptor")
    if descriptor["format"] not in (FORMAT, HEADER_FORMAT):
        raise ValueError("unexpected native original return timing format")


def verify(descriptor, directory, pricing, regular_file):
    validate_descriptor(descriptor, pricing)
    return reconstruct(descriptor["route_witness_sha256"], directory, pricing, regular_file, selection=descriptor)["sample"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("evidence_directory", type=Path)
    parser.add_argument("descriptor_sha256")
    args = parser.parse_args()
    evidence = runpy.run_path(str(PROOF / "padded-v2-pricing-evidence/check.py"))
    pricing = evidence["pricing_module"]()
    regular_file = evidence["regular_file"]
    try:
        raw = CUT["read_pin"](args.evidence_directory, args.descriptor_sha256, 65_536, pricing, regular_file)
        descriptor = json.loads(raw, object_pairs_hook=pricing.unique)
        print(json.dumps(verify(descriptor, args.evidence_directory, pricing, regular_file)))
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as error:
        parser.exit(1, str(error) + "\n")
