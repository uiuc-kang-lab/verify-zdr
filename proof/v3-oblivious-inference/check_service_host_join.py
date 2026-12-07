"""Join a trusted-client observation to the service's reported launch by signed Nitro epoch."""
import argparse
import hashlib
import json
from pathlib import Path
import tempfile

from canonical_candidate_profile import candidate, POSTFORK_PROFILES, supervised_evidence
from canonical_candidate_replay import launch_settings
from check_client_observation import check as check_client
from check_receiver_image import match_launch
from relay_extent import module_tools, signed_module
from replay_session import read_frames


def check_host_launch(run, launch, module, pcrs, launch_key):
    if (run["launch"] != launch or run["passed"] is not True
            or type(run["relay_exit"]) is not int or run["relay_exit"] != 0
            or run["initial_enclaves"] != [] or run["remaining_enclaves"] != []):
        raise ValueError("inconsistent or incomplete service host launch record")
    if (type(launch.get("ProcessID")) is not int or launch["ProcessID"] <= 0
            or type(launch.get("EnclaveCID")) is not int or not 3 <= launch["EnclaveCID"] < 0xffffffff):
        raise ValueError("invalid host-reported launch process or enclave CID")
    match_launch(module, run, pcrs, launch_key)
    instance, _ = launch_key(module, True)
    launch_settings(run, instance)
    return {"signed_module_id": module, "host_reported_launch_id": launch["EnclaveID"],
            "host_reported_vcpus": run["vcpus"], "host_reported_mib": run["requested_mib"]}


def check(session, service_run, verifier, profile, role, *, trace_dir=None):
    observation = check_client(session, verifier, profile, role, trace_dir=trace_dir)
    if "upstream_observer" not in observation:
        raise ValueError("missing standalone upstream observer record")
    policy_bytes = (session/"policy.json").read_bytes()
    offer = read_frames((session/"public-frames.bin").read_bytes())["offer"]
    if (hashlib.sha256(policy_bytes).hexdigest() != observation["policy_sha256"]
            or hashlib.sha256(offer).hexdigest() != observation["offer_sha256"]):
        raise ValueError("different offer or policy after client approval")

    image = supervised_evidence(profile)["image"]
    policy = json.loads(policy_bytes)
    pcrs = {k: policy[k.lower()] for k in ("PCR0", "PCR1", "PCR2")}
    if image["image_sha256"] != candidate(profile).image or pcrs != image["pcrs"]:
        raise ValueError("client policy differs from enrolled service image")
    run = json.loads((service_run/"result.json").read_bytes())
    launch = json.loads((service_run/"launch.json").read_bytes())
    with tempfile.TemporaryDirectory() as scratch:
        work = Path(scratch)
        tools = module_tools(work)
        module = signed_module(offer, launch, work, tools)
        joined = check_host_launch(run, launch, module, pcrs, tools[1])
    return dict(client=observation, service_epoch=joined, enrolled_image_sha256=image["image_sha256"],
                approved_pcrs=pcrs, host_inventory_authenticated=False, compared_host_clocks=False,
                physical_placement_verified=False)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("session", type=Path)
    parser.add_argument("service_run", type=Path)
    parser.add_argument("verifier", type=Path)
    parser.add_argument("--profile", choices=POSTFORK_PROFILES, required=True)
    parser.add_argument("--role", choices=("genuine", "cover"), required=True)
    parser.add_argument("--trace-dir", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.session, args.service_run, args.verifier, args.profile,
                           args.role, trace_dir=args.trace_dir), indent=2))
