"""Replay both public synthetic submissions against independently pinned Nitro policies."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from canonical_candidate_profile import candidate, FIXED_READER_RECIPIENT, supervised_evidence
from check_recipient_pair import validate_pair_host, verify_enrolled_service
from private_ingress_hardware import ARCHIVE, CALLER, CLIENT, FIELDS, HERE, ORIGIN
from relay_extent import module_tools, signed_module

VERIFIER = "0ba24c4260346d17ab319d3117994a50558937da3ad53f1bcfb8bb36880f6e70"
EIF = "30acc01a20244ceed9c6f5c3820a1790001e02058580152cc64d816ea635c7ce"


def demand(ok, reason):
    if not ok:
        raise ValueError(reason)


def verify(run, name, origin_verifier, service_verifier):
    return verify_profile(run, name, origin_verifier, service_verifier, ARCHIVE, EIF, ORIGIN, VERIFIER, CALLER, FIELDS)


def verify_profile(run, name, origin_verifier, service_verifier, archive, eif, origin, verifier, caller, fields, *, joined_service=False):
    from joined_service_enrollment import PROFILE, release, service_profile
    enrollment = release()["recipient"] if joined_service else json.loads((archive / "guest-image.json").read_bytes())
    demand(enrollment["image_sha256"] == eif and enrollment["components"]["/usr/bin/v3-recipient-origin"]["sha256"] == origin
           and enrollment["components"]["/opt/v3/nitro-framed-client"]["sha256"] == CLIENT, "different guest selection")
    demand(json.loads((run / "guest-image.json").read_bytes()) == enrollment, "different epoch enrollment")
    demand(sha256(origin_verifier.read_bytes()).hexdigest() == verifier, "wrong ingress offer verifier")
    host = json.loads((run / "host.json").read_bytes())
    demand(host.get("service_worker_profile") == (PROFILE if joined_service else None), "different service worker mode")
    service, _ = service_profile(joined_service)
    validate_pair_host(host, service["image"]["pcrs"], enrollment["pcrs"])
    record = (HERE / "native-gate-fixture" / name / "private.record").read_bytes()
    demand(type(host["caller_exit"]) is int and host["caller_exit"] == 0 and
           host["public_synthetic_fixture"] == name and host["public_input_sha256"] == sha256(record).hexdigest()
           and host["caller_sha256"] == caller and host["ingress_port"] == 5123, "different live caller or public input")
    values = {}
    for _, key, lo, hi in fields:
        values[key] = (run / f"{key}.bin").read_bytes()
        demand(lo <= len(values[key]) <= hi, "wrong ingress flight width")
    demand(sha256(values["response"]).digest() == values["receipt"], "receipt does not match encrypted response")
    origin_at, service_at = host["origin_offer_observed_at"], host["offer_observed_at"]
    demand(type(origin_at) == type(service_at) == int and 0 < origin_at <= service_at, "invalid observation times")
    origin_args = [origin_verifier, origin, *[enrollment["pcrs"][f"PCR{i}"] for i in range(3)],
                   values["origin-challenge"].hex(), str(origin_at)]
    result = json.loads(subprocess.check_output(origin_args, input=values["origin-offer"]))
    demand(result["challenge"] == origin_args[-2] and result["offer_sha256"] == sha256(values["origin-offer"]).hexdigest(),
           "wrong ingress verification transcript")
    for field in (1, 2, 5):
        wrong = origin_args.copy()
        wrong[field] = ("1" if wrong[field][0] == "0" else "0") + wrong[field][1:]
        demand(subprocess.run(wrong, input=values["origin-offer"], stdout=subprocess.DEVNULL,
                              stderr=subprocess.DEVNULL).returncode != 0, "accepted wrong origin policy or challenge")
    with TemporaryDirectory() as directory:
        work = Path(directory)
        origin_module = signed_module(values["origin-offer"], host["recipient"], work, module_tools(work))
    approval, service_module = verify_enrolled_service(service_verifier, (run/"service-challenge.bin").read_bytes(),
        service_at, (run/"service-offer.bin").read_bytes(), host["service"], require_limit=True, joined_service=joined_service)
    transcript = sha256()
    for _, key, _, _ in fields:
        transcript.update(len(values[key]).to_bytes(4, "big"))
        transcript.update(values[key])
    return dict(ingress_wire_sha256=transcript.hexdigest(),public_synthetic_fixture=name, public_input_sha256=host["public_input_sha256"],
                origin_module=origin_module, service_module=service_module, origin_approval=result,
                service_approval=approval, origin_image_sha256=eif, service_image_sha256=service["image"]["image_sha256"],
                caller_observed_success=True, request_ciphertext_sha256=sha256(values["request"]).hexdigest(),
                response_ciphertext_sha256=sha256(values["response"]).hexdigest())


def both(root, origin_verifier, service_verifier):
    rows = [verify(root / name, name, origin_verifier, service_verifier) for name in ("admitted", "refused")]
    left, right = rows
    demand(len({row[role] for row in rows for role in ("origin_module","service_module")}) == 4,
           "reused signed guest epoch")
    for key in ("public_input_sha256", "request_ciphertext_sha256", "response_ciphertext_sha256"):
        demand(left[key] != right[key], f"reused {key}")
    for role in ("origin_approval", "service_approval"):
        for key in ("responder_key", "challenge", "offer_sha256"):
            demand(left[role][key] != right[role][key], f"reused {role} {key}")
    if root.resolve() == ARCHIVE.resolve():
        pinned = json.loads((ARCHIVE / "wire-digests.json").read_bytes())
        demand(pinned == {row["public_synthetic_fixture"]: row["ingress_wire_sha256"] for row in rows},
               "ingress wire differs from the checked-in capture")
    return rows


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("origin_verifier",type=Path)
    cli.add_argument("service_verifier",type=Path)
    cli.add_argument("--archive",type=Path,default=ARCHIVE)
    a = cli.parse_args()
    print(json.dumps(both(a.archive,a.origin_verifier,a.service_verifier), indent=2))
