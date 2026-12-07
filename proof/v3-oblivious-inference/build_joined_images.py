"""Rebuild the measured joined service and its policy-bearing completion origin offline."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

from build_recipient_origin_eif import build as build_origin
from canonical_candidate_profile import candidate, FIXED_READER_RECIPIENT, supervised_evidence
from check_joined_service_elf import check
from image import a, build as build_service
from replay_image import replay

HERE = Path(__file__).resolve().parent
SERVICE = "616222bbfee578595026e70ece9a5c618a9ac12c762ac85309f0dcbbbf66000d"
PROFILE = "joined-worker-before-service-seal-v1"


def save(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")


def build(base, service, weights, origin, client, gate, output):
    native = check(service)
    if native["elf_sha256"] != SERVICE:
        raise ValueError("different joined release service")
    old_origin = a.load(HERE / "private-completion-fixture/guest-image.json")
    if a.record(origin) != old_origin["components"]["/usr/bin/v3-recipient-origin"]:
        raise ValueError("different completion origin")
    old = supervised_evidence(FIXED_READER_RECIPIENT)
    if output.exists():
        raise FileExistsError(output)
    with tempfile.TemporaryDirectory(dir=output.parent) as scratch:
        bundle = Path(scratch) / "bundle"
        bundle.mkdir()
        image = bundle / "service.eif"
        build_service(base, service, weights, image, bootstrap_pin=candidate(FIXED_READER_RECIPIENT).image,
                      title="v3-joined-service")
        manifest = a.load(bundle / "deployment.json")
        if manifest != dict(old["manifest"], executable_sha256=SERVICE):
            raise ValueError("different deployment inputs")
        artifacts = {"image/" + name: a.record(file) for name, file in {
            "service": service, "model.bf16": weights, "deployment.json": bundle/"deployment.json",
            "MODEL-LICENSE": a.ROOT/"models/LICENSE-QWEN"}.items()}
        describe = json.loads(subprocess.check_output(["nitro-cli","describe-eif","--eif-path",str(image)],
                              env=dict(os.environ, NITRO_CLI_LOGS_PATH=scratch)))
        measured = replay(image, describe, artifacts, old.get("bootstrap"))
        if measured["pcrs"]["PCR1"] != old["image"]["pcrs"]["PCR1"]:
            raise ValueError("different service bootstrap measurement")
        policy = bundle / "client-policy.json"
        save(policy, {"manifest": manifest, **{k.lower(): v for k,v in measured["pcrs"].items()}})
        policy_pin = a.record(policy)["sha256"]
        identity = build_origin(base, origin, client, gate, policy, bundle / "completion.eif",
                                stack_response_wire=True, policy_pin=policy_pin)
        before = old_origin["components"]
        expected = dict(before, **{"/opt/v3/policy.json": a.record(policy)})
        if identity["components"] != expected or identity["pcrs"]["PCR1"] != old_origin["pcrs"]["PCR1"]:
            raise ValueError("unexpected origin customer or bootstrap change")
        enrollment = {"profile": PROFILE, "native": native, "service": {"image": measured, "manifest": manifest},
                      "policy_sha256": policy_pin, "recipient": identity}
        save(bundle / "guest-image.json", identity)
        save(bundle / "enrollment.json", enrollment)
        bundle.rename(output)
        return enrollment


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for field in ("base", "service", "weights", "origin", "client", "gate", "output"):
        cli.add_argument(field, type=Path)
    print(json.dumps(build(**vars(cli.parse_args())), indent=2))
