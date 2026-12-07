"""Check the archived public frames, pinned client policy and time-dependent AWS offer."""
import argparse
from datetime import datetime
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "tee/release"))
import padded_qualification as padded


def replay(verifier, verifier_sha256, returned_session=False):
    directory = HERE / "returned-session" if returned_session else HERE
    session = json.loads((directory / ("summary.json" if returned_session else "session.json")).read_bytes())
    evidence = json.loads((HERE / "evidence.json").read_bytes())
    policy = (directory / "policy.json").read_bytes()
    manifest = json.loads((HERE.parent / "padded-successor-eif/deployment.json").read_bytes())
    fields = {"manifest": manifest, **{k.lower(): v for k, v in evidence["verified"]["measurements"].items()}}
    if json.loads(policy) != fields or session["image_sha256"] != evidence["image"]["sha256"]:
        raise ValueError("policy or image identity differs")
    wire = padded.legacy_offer.read_bounded(directory / "public-frames.bin", padded.MAX_CAPTURE)
    digest = hashlib.sha256(wire).hexdigest()
    if digest != session["public_capture_sha256"] or wire[:4] != (32).to_bytes(4, "big"):
        raise ValueError("capture identity or challenge framing differs")
    challenge = wire[4:36]
    offer = wire[40:40 + int.from_bytes(wire[36:40], "big")]
    lengths = padded.check_frames(wire, challenge, offer)
    if lengths != session["observed_payload_bytes"]:
        raise ValueError("observed frame sizes differ")
    if returned_session:
        start, end = session["offer_observed_at"], session["first_flight_observed_at"]
        if type(start) != int or type(end) != int or not 0 <= start <= end or end - start > 330:
            raise ValueError("invalid client verification window")
    else:
        start, end = (int(datetime.fromisoformat(session[k]).timestamp()) for k in ("start", "end"))
    accepted, rejected = [], []
    observed = None
    for at in range(start, end + 1):
        try:
            result = padded.check_offer(policy, challenge, at, offer, session["policy_sha256"],
                                        verifier_sha256, verifier)
        except ValueError as error:
            if str(error) != "Nitro offer verifier rejected the offer":
                raise
            rejected.append(at)
        else:
            accepted.append(at)
            if at == session["offer_observed_at"]:
                observed = result
    record = {"accepted_epoch_seconds": accepted, "rejected_epoch_seconds": rejected, "observed": observed,
              "public_payload_bytes": lengths, "capture_sha256": digest}
    if returned_session and (rejected or observed is None):
        raise ValueError("offer rejected within the client verification window")
    expected = json.loads((directory / "offer-replay.json").read_bytes())
    expected["observed"]["verifier_sha256"] = verifier_sha256
    if record != expected:
        raise ValueError("offer replay differs from recorded observations")
    return record


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("verifier", type=Path)
    parser.add_argument("verifier_sha256")
    parser.add_argument("--returned-session", action="store_true", help="verify the measured socket-return session")
    args = parser.parse_args()
    print(json.dumps(replay(args.verifier, args.verifier_sha256, args.returned_session), indent=2, sort_keys=True))
