"""Explicit x86 candidate identity, role selection and private capture evidence."""
from contextlib import contextmanager
from dataclasses import dataclass
import json
import os
from pathlib import Path
import stat
import time

from addressed_reference import digest
from development_profiles import DISPATCH_COVER, DISPATCH_REAL, SEPARATE_DEADLINES_POLICY

PROFILE = "canonical-prepared-v1"
ENCLAVE_NAME = "fv-zdr-canonical-prepared"
CLIENT = "31a5268a3e8f70478bda450e553669bb3777731db527acc142ba6e50641e47c8"
ENCODER = "c7b0da8cfe2275be826b8cc901c97a5737ac172ef5561d036d011a969039fb75"
ENCODER_BYTES = 7206312
IMAGE = "cfb165a288e587cf13641b11d21e21963ac1008e0769dd702c75916c48300c50"


SUPERVISED = "canonical-supervised-v1"
PUBLIC_LIFETIME = "canonical-public-lifetime-300-v1"
SPECIALIZED_WORKER = "specialized-worker-300-v1"
SUPERVISED_IMAGES = {
    SUPERVISED: "independent-service-image-evidence.json",
    PUBLIC_LIFETIME: "public-lifetime-300-image-evidence.json",
    SPECIALIZED_WORKER: "specialized-worker-300-image-evidence.json",
}


FIXED_ROUND_RECIPIENT = "fixed-round-recipient-v1"
PRELOADED_RECIPIENT = "preloaded-recipient-v1"
VERIFIED_RECIPIENT = "verified-recipient-v1"
FIXED_POSITION_RECIPIENT = "fixed-position-recipient-v1"
UNIFORM_PUBLICATION_RECIPIENT = "uniform-publication-recipient-v1"
UNIFORM_QUALIFICATION_RECIPIENT = "uniform-qualification-recipient-v1"
UNIFORM_UNPACK_RECIPIENT = "uniform-unpack-recipient-v1"
UNIFORM_EXCHANGE_RECIPIENT = "uniform-exchange-recipient-v1"
UNIFORM_DECODE_RECIPIENT = "uniform-decode-recipient-v1"
ALLOCATION_FREE_WITHHELD_RECIPIENT = "allocation-free-withheld-recipient-v1"
COMMON_REFUSAL_RECIPIENT = "common-refusal-recipient-v1"
FRAMED_RECIPIENT = "framed-recipient-v1"
JOINED_FRAMED_RECIPIENT = "framed-recipient-v2"
POSTFORK_RECIPIENT = "framed-recipient-v3"
DIRECT_FRAME_RECIPIENT = "framed-recipient-v4"
BALANCED_FRAME_RECIPIENT = "framed-recipient-v5"
NATIVE_STAGE_RECIPIENT = "framed-recipient-v6"
COMPLETION_STAGE_RECIPIENT = "framed-recipient-v7"
FIXED_READER_RECIPIENT = "framed-recipient-v8"
COMPLETION_STAGE_PROFILES = (COMPLETION_STAGE_RECIPIENT, FIXED_READER_RECIPIENT)
NATIVE_STAGE_PROFILES = (NATIVE_STAGE_RECIPIENT, *COMPLETION_STAGE_PROFILES)
BALANCED_GATE_PROFILES = (BALANCED_FRAME_RECIPIENT, *NATIVE_STAGE_PROFILES)
DIRECT_FRAME_PROFILES = (DIRECT_FRAME_RECIPIENT, *BALANCED_GATE_PROFILES)
POSTFORK_PROFILES = (POSTFORK_RECIPIENT, *DIRECT_FRAME_PROFILES)
JOINED_FRAMED_PROFILES = (JOINED_FRAMED_RECIPIENT, *POSTFORK_PROFILES)
FRAMED_PROFILES = (FRAMED_RECIPIENT, *JOINED_FRAMED_PROFILES)
UNIFORM_DECODE_PROFILES = (*FRAMED_PROFILES, UNIFORM_DECODE_RECIPIENT, ALLOCATION_FREE_WITHHELD_RECIPIENT, COMMON_REFUSAL_RECIPIENT)
UNIFORM_EXCHANGE_PROFILES = (UNIFORM_EXCHANGE_RECIPIENT, *UNIFORM_DECODE_PROFILES)
PRIVATE_NOTIFICATION_PROFILES = (VERIFIED_RECIPIENT, FIXED_POSITION_RECIPIENT, UNIFORM_PUBLICATION_RECIPIENT,
                                 UNIFORM_QUALIFICATION_RECIPIENT, UNIFORM_UNPACK_RECIPIENT, *UNIFORM_EXCHANGE_PROFILES)
PRELOADED_PROFILES = {PRELOADED_RECIPIENT: "preloaded_reference", VERIFIED_RECIPIENT: "verified_reference",
                      FIXED_POSITION_RECIPIENT: "verified_reference", UNIFORM_PUBLICATION_RECIPIENT: "verified_reference",
                      UNIFORM_QUALIFICATION_RECIPIENT: "verified_reference", UNIFORM_UNPACK_RECIPIENT: "verified_reference",
                      **dict.fromkeys(UNIFORM_EXCHANGE_PROFILES, "verified_reference")}
FIXED_ROUND_PROFILES = (FIXED_ROUND_RECIPIENT, *PRELOADED_PROFILES)
MEASURED_IMAGES = {**SUPERVISED_IMAGES, **dict.fromkeys(FIXED_ROUND_PROFILES, "fixed-round-recipient-image.json"),
                   FIXED_POSITION_RECIPIENT: "fixed-position-recipient-image.json",
                   UNIFORM_PUBLICATION_RECIPIENT: "uniform-publication-recipient-image.json",
                   UNIFORM_QUALIFICATION_RECIPIENT: "uniform-qualification-recipient-image.json",
                   UNIFORM_UNPACK_RECIPIENT: "uniform-unpack-recipient-image.json",
                   UNIFORM_EXCHANGE_RECIPIENT: "uniform-exchange-recipient-image.json",
                   UNIFORM_DECODE_RECIPIENT: "uniform-decode-recipient-image.json",
                   ALLOCATION_FREE_WITHHELD_RECIPIENT: "allocation-free-withheld-recipient-image.json",
                   COMMON_REFUSAL_RECIPIENT: "common-refusal-recipient-image.json",
                   **dict.fromkeys(FRAMED_PROFILES,"common-refusal-recipient-image.json")}


@dataclass(frozen=True)
class Candidate:
    name: str
    client: str
    encoder: str
    encoder_bytes: int
    policy: str
    image: str


def candidate(name=None):
    if name in (None, PROFILE):
        return Candidate(PROFILE, CLIENT, ENCODER, ENCODER_BYTES, SEPARATE_DEADLINES_POLICY, IMAGE)
    if name in MEASURED_IMAGES:
        evidence = supervised_evidence(name)
        return Candidate(name, evidence["client"]["sha256"], evidence["encoder"]["sha256"],
                         evidence["encoder"]["bytes"], evidence["policy_sha256"], evidence["image"]["image_sha256"])
    raise ValueError("unknown candidate profile")


def supervised_evidence(name=SUPERVISED):
    # This committed measurement is independent of the bundle and session supplied by the caller.
    evidence = json.loads(Path(__file__).with_name(MEASURED_IMAGES[name]).read_bytes())
    if name in FRAMED_PROFILES:
        from check_genuine_frame import CLIENT, JOINED_CLIENT
        framed_client = JOINED_CLIENT if name in JOINED_FRAMED_PROFILES else CLIENT
        if name in DIRECT_FRAME_PROFILES:
            from check_genuine_frame import DIRECT_CLIENT
            evidence["client"] = {"sha256": DIRECT_CLIENT, "bytes": 16321680}
        else:
            evidence["client"] = {"sha256": framed_client, "bytes": 16323160}
    if name in PRELOADED_PROFILES:
        evidence.update(profile=name, reference=evidence[PRELOADED_PROFILES[name]])
    return evidence


def public_lifetime_seconds(profile):
    if profile in MEASURED_IMAGES:
        return supervised_evidence(profile).get("public_lifetime_seconds")
    return None


def check_supervised_service(path, profile):
    evidence = supervised_evidence(profile)
    identity = {"bytes": path.stat().st_size, "sha256": digest(path)}
    if identity != evidence["service"] or identity != evidence["image"]["customer_files"]["rootfs/service"]:
        raise ValueError("different service from enrolled EIF")
    return identity


def ordinary_weights(repository):
    source = repository/".tools/qwen3/weights.bf16"
    if not source.exists():
        source = repository/"target/padded-successor-image/model.bf16"
    return source.resolve(strict=True)


@contextmanager
def fixed_round_checkpoint():
    from addressed_reference import WEIGHTS
    from mailbox_placement import CHECKPOINT_BYTES, sealed_image
    source = ordinary_weights(Path(__file__).resolve().parents[2])
    with sealed_image(source, CHECKPOINT_BYTES, WEIGHTS, "fixed-round-checkpoint") as fd:
        yield Path(f"/proc/self/fd/{fd}")


def select(role, client_digest, encoder_digest, policy_digest, seconds, gated, receipt_output, addressed, profile=None):
    pins = candidate(profile)
    if (role not in ("genuine","cover") or client_digest != pins.client or encoder_digest != pins.encoder
            or policy_digest != pins.policy):
        raise ValueError("different canonical candidate role, executable, encoder or policy")
    if not (type(seconds) is int and 1 <= seconds <= 210 and gated and receipt_output
            and bool(addressed) == (role == "cover")):
        raise ValueError("candidate requires measured receipt-gated output and an addressed cover reference")
    # Select the supervisor behavior only. Capture records the actual ELF.
    return DISPATCH_REAL if role == "genuine" else DISPATCH_COVER


def record_enrollment(output, child, observer, role, encoder_fd, profile=None):
    pins = candidate(profile)
    task = Path("/proc")/str(child.pid)
    # Popen can return after exec commits, before the kernel has published
    # the new environment in procfs. The child cannot finish authentication
    # while this trusted reader is still holding the relay before forwarding.
    raw_env = (task/"environ").read_bytes()
    while not raw_env and child.poll() is None and time.monotonic_ns() < observer.deadline:
        time.sleep(.001)
        raw_env = (task/"environ").read_bytes()
    observed = [entry for entry in raw_env.split(b"\0")
                if entry.startswith(b"V3_TRUSTED_CLIENT_ROLE=")]
    expected = b"V3_TRUSTED_CLIENT_ROLE=" + role.encode()
    stdin = (task/"fd/0").stat()
    is_cover = role == "cover"
    with os.fdopen(os.pidfd_open(child.pid), "rb", buffering=0) as live:
        inode = os.fstat(live.fileno()).st_ino
    if (child.pid != observer.client_pid or observer.enrolled_inode != inode or observed != [expected]
            or digest(task/"exe") != pins.client or digest(Path(f"/proc/self/fd/{encoder_fd}")) != pins.encoder
            or not (stat.S_ISSOCK(stdin.st_mode) if is_cover else stat.S_ISFIFO(stdin.st_mode))):
        raise ValueError("live candidate executable, helper, role or stdin differs from enrollment")
    peer = observer.client_end if is_cover else child.stdin
    parent = os.fstat(peer.fileno())
    if (stdin.st_dev,stdin.st_ino) != (parent.st_dev,parent.st_ino):
        raise ValueError("candidate stdin differs from the supervisor endpoint")
    record = dict(profile=pins.name, role=role, client_sha256=pins.client, encoder_sha256=pins.encoder,
                  policy_sha256=pins.policy, pid=child.pid, process_inode=observer.enrolled_inode,
                  stdin_kind="socket" if is_cover else "pipe", stdin_inode=stdin.st_ino)
    if pins.name in UNIFORM_DECODE_PROFILES and not is_cover:
        record["stdin_writer_fd"] = child.stdin.fileno()
    (output/"candidate-enrollment.json").write_text(json.dumps(record,indent=2)+"\n")
