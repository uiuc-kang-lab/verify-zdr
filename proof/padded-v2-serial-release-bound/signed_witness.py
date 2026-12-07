"""Verify the selected signed serial route from its digest-named release inputs."""
import argparse
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

PROOF = Path(__file__).resolve().parents[1]
QUALIFIER = PROOF / "padded-native-v2-serial-qualification/qualify.py"
LEASE = PROOF / "padded-native-serial-launch-custody/custody.py"
READINESS = PROOF / "padded-native-serial-launch-readiness/readiness.py"
FORMAT = "fv-zdr/padded-v2-serial-route-witness/v1"
IDENTITIES = ("address", "launch_id", "port", "relay_pid", "relay_start_ticks", "enclave_cid",
              "expected_operator_spki", "expected_observer_spki", "challenge")


def verify_retirement(work, qualifier, files, paths, statement):
    custody = runpy.run_path(str(LEASE))
    installed = statement["authorized_installation"]
    claim = custody["lease_payload"](installed, statement["installation_signature_sha256"], files["launch"])
    if paths["launch_claim"].read_bytes() != claim:
        raise ValueError("signed retirement names a different original lease")
    inventory = paths["retirement_inventory"].read_bytes()
    payload = custody["retirement_payload"](installed["enrollment"]["launch_id"], files["launch_claim"], inventory)
    signature = qualifier["signed_snapshot"](work, "retirement.json", payload,
                                              paths["retirement_signature"], paths["observer_key"])
    return {"claim_sha256": files["launch_claim"], "inventory_sha256": files["retirement_inventory"],
            "observer_signature_sha256": signature}


def verify_readiness(files, paths, launch, identities, route):
    source = runpy.run_path(str(READINESS))
    authorities = {name: value for name, value in identities.items() if name != "challenge"}
    authorities.update({name: paths[name] for name in
                        ("client", "policy", "operator_key", "observer_key", "installation_signature")})
    report = json.loads(source["verify"](
        **authorities, before=paths["readiness_before"], launch=launch, running=paths["readiness_running"],
        expected_before_sha256=files["readiness_before"], expected_launch_sha256=files["launch"],
        expected_running_sha256=files["readiness_running"], statement=paths["readiness_statement"],
        observer_signature=paths["readiness_signature"], lease_claim=paths.get("launch_claim"),
        expected_lease_sha256=files.get("launch_claim"),
    ))
    started = report["statement"]
    if started["installation_sha256"] != route["statement"]["installation_sha256"]:
        raise ValueError("signed readiness and route use different approved installations")
    return {"statement_sha256": report["statement_sha256"],
            "observer_signature_sha256": report["observer_signature_sha256"],
            "lease_claim_sha256": report["lease_claim_sha256"], "measurements": started["measurements"]}


def source_layout(qualifier):
    base = qualifier["BASE"]
    signature = base["SIGNATURE_LIMIT"]
    limits = {
        "client": ("client", base["launcher"].CLIENT_BYTES),
        "policy": ("policy.json", base["POLICY_BYTES"]),
        "policy_signature": ("policy.json.sig", signature),
        "operator_key": ("operator.pub", 65_536),
        "observer_key": ("observer.pub", 65_536),
        "installation_signature": ("installation.sig", signature),
        "observer_signature": ("observer.sig", signature),
        "launch": ("launch.json", base["CAPTURE_LIMITS"]["launch.json"]),
        "socket_returns": ("socket-returns.json", qualifier["OLD"]["SOCKET_LIMIT"]),
        "serial_capture": ("serial-capture.json", qualifier["SERIAL_LIMIT"]),
    }
    optional = {"authorized_pending": ("pending.json", 512),
                "authorized_return": ("return.json", 512), "response_frame": ("response.bin", 61_474)}
    lease = {"launch_claim": ("claim.json", 16_384)}
    retirement = {"retirement_inventory": ("inventory.json", 65_536), "retirement_signature": ("retire.sig", signature)}
    readiness = {"readiness_before": ("ready-before.json", 65_536), "readiness_running": ("ready-running.json", 65_536),
                 "readiness_statement": ("ready-statement.json", 65_536), "readiness_signature": ("ready.sig", signature)}
    return limits, optional, lease, retirement, readiness


def verify(document, directory, pricing, regular_file, inspect_cut=None):
    pricing.fields(document, ("format", "enrollment", "files"), "signed serial route witness")
    if document["format"] != FORMAT:
        raise ValueError("unexpected signed serial route witness")
    identities = document["enrollment"]
    pricing.fields(identities, IDENTITIES, "selected serial witness enrollment")
    if type(identities["enclave_cid"]) is not int or identities["enclave_cid"] < 4:
        raise ValueError("serial route witness lacks a selected enclave CID")
    qualifier = runpy.run_path(str(QUALIFIER))
    limits, optional, lease, retirement, readiness = source_layout(qualifier)
    files = document["files"]
    allowed = limits | optional | lease | retirement | readiness
    if type(files) is not dict or not limits.keys() <= files.keys() <= allowed.keys():
        raise ValueError("wrong source files for the signed serial route witness")
    retired = files.keys() & retirement.keys()
    if retired and (retired != retirement.keys() or "launch_claim" not in files):
        raise ValueError("a signed retirement needs its original lease, inventory and signature")
    ready = files.keys() & readiness.keys()
    if ready and ready != readiness.keys():
        raise ValueError("signed readiness needs its exact inventories, statement and signature")
    if "launch_claim" in files and not (retired or ready):
        raise ValueError("the launch claim needs signed readiness or retirement")

    with tempfile.TemporaryDirectory(prefix="serial-release-witness-") as scratch:
        work = Path(scratch)
        paths = {}
        for name, pin in files.items():
            pricing.hash_pin(pin, name)
            filename, size = allowed[name]
            with regular_file(directory / pin) as stream:
                raw = stream.read(size + 1)
            if len(raw) > size or pricing.digest(raw) != pin:
                raise ValueError(f"serial route witness input differs: {name}")
            path = work / filename
            path.write_bytes(raw)
            paths[name] = path
        paths.pop("policy_signature")
        launch_path = paths.pop("launch")
        launch = json.loads(launch_path.read_bytes(), object_pairs_hook=pricing.unique)
        if (launch["EnclaveID"] != identities["launch_id"] or type(launch["EnclaveCID"]) is not int
                or launch["EnclaveCID"] != identities["enclave_cid"]):
            raise ValueError("serial route witness has a different selected launch or CID")
        supporting = {name: paths.pop(name) for name in ready | retired | (files.keys() & lease.keys())}
        receipt = json.loads(qualifier["qualify"](**identities, **paths))
        observed = receipt["statement"]["stopped_evidence"]["projection"]
        guard = observed["relay_custody"]
        if not guard or not guard["checks"] or guard.get("vsock_binding") is None:
            raise ValueError("signed stop lacks a reached upstream VSOCK sample")
        stages = {}
        if ready:
            stages["verified_readiness"] = verify_readiness(files, {**paths, **supporting}, launch_path,
                                                           identities, receipt)
        if retired:
            stages["verified_retirement"] = verify_retirement(
                work, qualifier, files, {**supporting, "observer_key": paths["observer_key"]}, receipt["statement"])
        if inspect_cut is not None:
            stages["verified_cut"] = inspect_cut(work, qualifier, identities, paths, receipt)

    statement = receipt["statement"]
    installed = statement["authorized_installation"]
    return {"statement_sha256": receipt["statement_sha256"],
            "observer_signature_sha256": receipt["observer_signature_sha256"],
            "installation_sha256": statement["installation_sha256"],
            "enrollment": installed["enrollment"],
            "enclave_cid": installed["relay"]["enclave_cid"], "guest_port": installed["relay"]["guest_port"],
            "reached_upstream_samples": len(guard["checks"]), **stages}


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
