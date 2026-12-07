"""Test the protected stopped endorsement with real ephemeral signatures."""
from contextlib import contextmanager
import hashlib
import json
import lzma
from pathlib import Path
import runpy
import stat
import subprocess
import sys
import tempfile

import qualify

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
ARCHIVE = PROOF / "padded-x86-nitro/native-client-session"
STOP = PROOF / "padded-native-v2-stop-capture"
BINARY = ARCHIVE.parent / "nitro-client-x86.xz"


def openssl(*args):
    subprocess.run(["openssl", *args], capture_output=True, check=True)


def key(work, name):
    secret = work / f"{name}.key"
    public = work / f"{name}.pub"
    openssl("genpkey", "-algorithm", "EC", "-pkeyopt", "ec_paramgen_curve:P-256", "-out", secret)
    openssl("pkey", "-in", secret, "-pubout", "-out", public)
    pin, _ = qualify.BASE["witness"].snapshot_public(public, work / f"{name}.snapshot")
    return secret, public, pin


def sign(secret, message, signature):
    openssl("dgst", "-sha256", "-sign", secret, "-out", signature, message)


def reject(action, fragment):
    try:
        action()
    except (OSError, ValueError) as error:
        if fragment and fragment not in str(error):
            raise
    else:
        raise ValueError("negative control accepted")


@contextmanager
def fixture(work):
    operator, operator_pub, operator_pin = key(work, "operator")
    observer, observer_pub, observer_pin = key(work, "observer")
    policy = work / "policy.json"
    policy.write_bytes((ARCHIVE / "policy.json").read_bytes())
    sign(operator, policy, policy.with_suffix(".json.sig"))
    client = work / "x86-client"
    client.write_bytes(lzma.decompress(BINARY.read_bytes()))
    socket_returns = work / "socket-prefix.json"
    event_journal = work / "stop-journal.json"
    trusted = dict(client=client, policy=policy, operator_key=operator_pub, observer_key=observer_pub,
                   expected_operator_spki=operator_pin, expected_observer_spki=observer_pin,
                   socket_returns=socket_returns, event_journal=event_journal)
    yield trusted, observer


def set_cut(inputs, raw, journal):
    inputs["socket_returns"].write_bytes(raw)
    inputs["event_journal"].write_text(json.dumps(journal))
    return dict(inputs, launch_id=journal["launch_id"], address=journal["address"],
                challenge=journal["challenge"])


def endorse(work, inputs, observer):
    payload = qualify.qualify(**inputs)
    subject = work / "stop-review.json"
    signature = work / "stop-review.json.sig"
    subject.write_bytes(payload)
    sign(observer, subject, signature)
    receipt = json.loads(qualify.qualify(observer_signature=signature, **inputs))
    if receipt["operation"] != "verified_protected_stop_review" or receipt["statement"] != json.loads(payload):
        raise ValueError("verified statement differs from the endorsed subject")
    return receipt, signature


def prior_fixtures():
    old_path = sys.path[:]
    try:
        sys.path.insert(0, str(STOP))
        return runpy.run_path(str(STOP / "check.py"))
    finally:
        sys.path[:] = old_path


def exercise(work):
    source = prior_fixtures()
    original, parts, challenge, ends = source["archived"]()
    cut = source["cut"]
    with fixture(work) as (paths, observer):
        early, prechallenge = cut(original, parts, 1, None)
        inputs = set_cut(paths, early, prechallenge)
        review, signature = endorse(work, inputs, observer)
        statement = review["statement"]
        reach = statement["stopped_evidence"]["reach"]
        if statement["enrollment"]["challenge"] is not None or reach["challenge_bytes_observed"] != 0:
            raise ValueError("early endorsement acquired a later challenge")
        if any(reach[name] is not None for name in ("prompt", "local_completion", "service_confirmation")):
            raise ValueError("early endorsement promoted an unresolved event")
        changed = dict(prechallenge, stop_ns=prechallenge["stop_ns"] + 1)
        changed_inputs = set_cut(paths, early, changed)
        reject(lambda: qualify.qualify(observer_signature=signature, **changed_inputs), "signature does not match")
        reformatted = json.dumps(prechallenge, indent=2).encode()
        inputs = set_cut(paths, early, prechallenge)
        inputs["event_journal"].write_bytes(reformatted)
        qualify.qualify(**inputs)
        reject(lambda: qualify.qualify(observer_signature=signature, **inputs), "signature does not match")

        pending, pending_journal = cut(original, parts, ends["response"] - 1, challenge, prompt=True, pending=True)
        inputs = set_cut(paths, pending, pending_journal)
        review, signature = endorse(work, inputs, observer)
        still_waiting = review["statement"]["stopped_evidence"]["reach"]
        if (still_waiting["pending_call"] is None or still_waiting["pending_call"]["method"] != "send"
                or still_waiting["challenge_bytes_observed"] != 32 or still_waiting["prompt"] is not True):
            raise ValueError("lost the reached pending send and accepted prompt")

        returned, returned_journal = cut(original, parts, ends["response"], challenge, prompt=True, marker=True)
        inputs = set_cut(paths, returned, returned_journal)
        reject(lambda: qualify.qualify(observer_signature=signature, **inputs), "signature does not match")
        review, signature = endorse(work, inputs, observer)
        resumed = review["statement"]["stopped_evidence"]["reach"]
        if (resumed["pending_call"] is not None or resumed["returned_calls"] != still_waiting["returned_calls"] + 1
                or resumed["local_completion"] is not True or resumed["service_confirmation"] is not None):
            raise ValueError("returned status conflated with the pending invocation or service confirmation")

        for key_name, value, message in (
            ("expected_observer_spki", "0" * 64, "independently selected SPKI"),
            ("address", inputs["address"] + 1, "another enrollment"),
            ("launch_id", "crossed enrollment", "another enrollment"),
            ("challenge", None, "another enrollment"),
        ):
            reject(lambda: qualify.qualify(**dict(inputs, **{key_name: value})), message)
        same_key = dict(inputs, observer_key=inputs["operator_key"],
                        expected_observer_spki=inputs["expected_operator_spki"])
        reject(lambda: qualify.qualify(**same_key), "same signing components")
        bad_policy = paths["policy"].with_suffix(".json.sig")
        operator_signature = bad_policy.read_bytes()
        sign(observer, paths["policy"], bad_policy)
        try:
            reject(lambda: qualify.qualify(**inputs), "signature does not match")
        finally:
            bad_policy.write_bytes(operator_signature)

        protected = work / "protected.json"
        qualify.write_protected(protected, qualify.qualify(observer_signature=signature, **inputs))
        if stat.S_IMODE(protected.stat().st_mode) != 0o600:
            raise ValueError("stopped receipt must be owner-only")
        reject(lambda: qualify.write_protected(protected, b"replaced"), "")


def main():
    with tempfile.TemporaryDirectory(prefix="v2-stop-signature-check-") as directory:
        exercise(Path(directory))
    files = {
        HERE / "qualify.py", HERE / "check.py", STOP / "check.py", BINARY,
        ARCHIVE / "policy.json", ARCHIVE / "public-frames.bin", ARCHIVE / "socket-returns.json",
        ARCHIVE.with_name("native-client-session-evidence.json"),
        ARCHIVE.with_name("image-evidence.json"),
        PROOF / "padded-native-v2-qualification/check.py",
        PROOF / "padded-successor-nitro/replay_returns.py",
        qualify.STOP["QUALIFIER"],
        *[PROOF / name for name in qualify.STOP["profile"]()],
        *[ROOT / "tee/release" / name for name in (
            "gate.py", "observer_tcp_returns.py", "padded_qualification.py", "qualify_offer.py",
            "qualify_witnessed_session.py", "run_padded_v2.py")],
    }
    return {
        "uses_real_ephemeral_operator_and_observer_signatures": True,
        "live_x86_witness": False,
        "qualified_fixture_cuts": ["before full challenge", "pending response send", "same response send returned"],
        "rejected": ["revised stop sample under old signature", "journal re-encoding under old signature",
                     "pending signature reused after return",
                     "wrong observer SPKI", "crossed address", "crossed launch", "omitted reached challenge",
                     "same signer", "wrong policy signature", "protected receipt overwrite"],
        "inputs_sha256": {str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest()
                          for path in files},
    }


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
