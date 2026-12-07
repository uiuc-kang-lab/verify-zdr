"""Select one fixed service, its inner-client policy and the matching origin image."""
import json
from pathlib import Path

from canonical_candidate_profile import candidate, FIXED_READER_RECIPIENT, supervised_evidence

HERE = Path(__file__).resolve().parent
PROFILE = "joined-worker-before-service-seal-v1"


def release():
    row = json.loads((HERE / "joined-service-enrollment.json").read_bytes())
    if row["profile"] != PROFILE:
        raise ValueError("different joined service enrollment")
    return row


def service_profile(joined):
    if joined:
        row = release()
        return row["service"], row["policy_sha256"]
    return supervised_evidence(FIXED_READER_RECIPIENT), candidate(FIXED_READER_RECIPIENT).policy
