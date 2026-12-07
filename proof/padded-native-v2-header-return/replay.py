"""Replay the stopped development launch, independent public header, and both signatures."""
import argparse
import json
from pathlib import Path
import runpy
import tempfile

from header import verified_header

HERE = Path(__file__).resolve().parent
HARDWARE = runpy.run_path(str(HERE.parent / "padded-native-v2-hardware-stops/check.py"))
read = HARDWARE["read"]


def timing_receipt(folder, work, inputs, request, lane, output, *, custody):
    materializer = runpy.run_path(str(HERE.parent / "padded-v2-native-return-materializer/materialize.py"))
    package = materializer["PACKAGE"]
    source = work / "route"
    enrollment = {key: inputs[key] for key in package["ROUTE"]["IDENTITIES"]}
    paths = {key: value for key, value in inputs.items() if key not in enrollment}
    paths.update(launch=folder / "launch.json", policy_signature=folder / "policy.json.sig")
    if custody:
        paths.update(launch_claim=folder / "launch-claim.json", readiness_before=folder / "before.json",
                     readiness_running=folder / "running.json", readiness_statement=folder / "readiness.json",
                     readiness_signature=folder / "readiness.sig", retirement_inventory=folder / "retirement-inventory.json",
                     retirement_signature=folder / "retirement.sig")
        manifest = work / "sources.json"
        manifest.write_bytes(package["PRICING"].canonical({"enrollment": enrollment,
                             "files": {role: str(path) for role, path in paths.items()}}))
        pin = package["pack"](manifest, source)
    else:
        source.mkdir(mode=0o700)
        _, limits = package["source_limits"]()
        files = {role: package["store"](source, package["read_bounded"](path, limits[role])) for role, path in paths.items()}
        route = {"format": package["ROUTE"]["FORMAT"], "enrollment": enrollment, "files": files}
        pin = package["store"](source, package["PRICING"].canonical(route))
    selection = {"format": materializer["NATIVE"]["HEADER_FORMAT"], "route_witness_sha256": pin,
                 "current_request": request, "current_lane": lane}
    draft = materializer["materialize"](source, pin, output, header_selection=selection)
    sample = read(output / draft)["unsigned_sample"]
    return {"authority": "development", "route_witness_sha256": pin, "unsigned_draft_sha256": draft,
            "descriptor_sha256": sample["native_return_sha256"], "observation_sha256": sample["observation_sha256"]}


def replay(folder, client, verifier, work, timing_output=None, *, custody=False):
    launch = read(folder / "launch.json")
    lifecycle = read(folder / "result.json")
    live, = lifecycle["running"]
    install = read(folder / "installation.json")
    relay = install["relay"]
    archive = folder / "capture"
    if (not lifecycle["passed"] or lifecycle["initial_enclaves"] or lifecycle["remaining_enclaves"]
            or lifecycle["final_small_hugepages"] != lifecycle["initial_small_hugepages"]
            or lifecycle["launch"] != launch or any(live[k] != v for k,v in launch.items())
            or live["Flags"] != "NONE" or live["State"] != "RUNNING"
            or not live["Measurements"].items() >= install["selected_fixed_profile"]["pcrs"].items()):
        raise ValueError("incomplete original launch or cleanup")
    policy = work / "policy.json"
    policy.write_bytes((archive / "policy.json").read_bytes())
    policy.with_suffix(".json.sig").write_bytes((folder / "policy.json.sig").read_bytes())
    observer = HARDWARE["replay_session"].observer(work)
    challenge = HARDWARE["approval"](archive, policy, verifier, observer, launch["EnclaveID"], work)
    request = dict(address=0, ordinal=15, leg="upstream_relay", method="recv", demand=4)
    if read(folder / "nomination.json") != request:
        raise ValueError("different preselected return")
    lane = {"ticket": {"socket": 0, "phase": 4, "offset": 0, "budget": 4}, "have": 0, "closed": False}
    inputs = dict(client=client, policy=policy, operator_key=folder / "development-operator.pub",
                  observer_key=folder / "development-observer.pub", expected_operator_spki=install["operator_spki_der_sha256"],
                  expected_observer_spki=install["observer_spki_der_sha256"], address=0, launch_id=launch["EnclaveID"],
                  port=relay["port"], relay_pid=relay["pid"], relay_start_ticks=relay["start_ticks"],
                  enclave_cid=launch["EnclaveCID"], installation_signature=folder / "installation.sig",
                  observer_signature=folder / "stopped.sig", serial_capture=folder / "private-stop.json",
                  socket_returns=archive / "socket-returns.json", challenge=challenge)
    result = verified_header(current_request=request, current_lane=lane, **inputs)
    if (result["returned_hex"] != "0000f01e" or result["after"] != {**lane, "have": 4}
            or result["statement_sha256"] != HARDWARE["digest"](folder / "stopped.json")):
        raise ValueError("unexpected returned header cut")
    for invalid, message in (({**lane, "have": 1}, "current lane differs from the signed cursor"),
                             ({**lane, "closed": 0}, "current lane differs from the signed cursor")):
        try:
            verified_header(current_request=request, current_lane=invalid, **inputs)
        except ValueError as exc:
            if str(exc) != message:
                raise
        else:
            raise ValueError("accepted a different typed lane")
    if timing_output is not None:
        return timing_receipt(folder, work, inputs, request, lane, timing_output, custody=custody)
    return {"authority": "development", "statement_sha256": result["statement_sha256"],
            "observer_signature_sha256": result["observer_signature_sha256"], "request": request,
            "before": lane, "after": result["after"], "returned_hex": result["returned_hex"],
            "wrapper_duration_ns": result["wrapper_after_ns"] - result["wrapper_before_ns"],
            "rejected_current_lane_controls": 2}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("capture", "client", "verifier"):
        parser.add_argument(name, type=Path)
    outputs = parser.add_mutually_exclusive_group()
    outputs.add_argument("--custody-timing-output", type=Path, help="require signed readiness and retirement on the original lease")
    outputs.add_argument("--timing-output", type=Path, help="materialize a new protected directory and print its timing receipt")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(replay(args.capture.resolve(), args.client.resolve(), args.verifier.resolve(), Path(work),
                                args.timing_output or args.custody_timing_output, custody=args.custody_timing_output is not None),
                         sort_keys=True, indent=2))
