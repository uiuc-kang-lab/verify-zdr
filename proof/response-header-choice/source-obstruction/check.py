"""Check the two-socket fixture against the fixed-address private-menu premises."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
GAME = HERE.parent
SESSIONS = ROOT / "proof/shared-responder-v2"
SOURCE = HERE / "socket_pair.rs"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def qualify():
    parent = json.loads((GAME / "evidence.json").read_text())
    archive = SESSIONS / "response-handoff-sessions.json"
    native = json.loads(archive.read_text())
    profiled = SESSIONS / "profiled-response-sessions.json"
    if digest(archive) != json.loads(profiled.read_text())["native_predecessor_sha256"]:
        raise ValueError("two-socket native predecessor changed")
    inputs = [SOURCE, Path(__file__), archive, profiled, GAME / "evidence.json"]
    for relative, expected in parent["source_sha256"].items():
        path = ROOT / relative
        if digest(path) != expected:
            raise ValueError(relative)
        inputs.append(path)
    fixture = SESSIONS / "handoff_sessions.rs.in"
    if digest(fixture) != native["source_sha256"][fixture.name]:
        raise ValueError("two-socket fixture source changed")
    inputs.append(fixture)
    profile = json.loads(profiled.read_text())
    profile_source = SESSIONS / "profiled_response_vectors.py"
    if digest(profile_source) != profile["source_sha256"][str(profile_source.relative_to(ROOT))]:
        raise ValueError("profile runner source changed")
    inputs.append(profile_source)
    fixed_socket_headers = [int(re.search(r" header=(\d+),", row)[1]) for row in profile["executions"]]
    if fixed_socket_headers != [31, 31, 31]:
        raise ValueError("archived source headers changed")
    ordinary = native["normal_response_policy"]["socket"]
    cancelled = native["half_closed_response_policy"]["socket"]
    if ordinary == cancelled or native["returned_request_ciphertext_bytes"] != [38, 38]:
        raise ValueError("archived addressed observations changed")
    if any(arm["normal_model_polls"] != 15 or arm["cancelled_model_polls"] != 1
           for arm in native["cases"].values()):
        raise ValueError("archived poll observations changed")

    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    for name, expected in parent["tools_sha256"].items():
        if digest(verus.parent / name) != expected:
            raise ValueError(name)
    rustc = Path(subprocess.check_output(["rustup", "which", "rustc"], text=True).strip())
    if digest(rustc) != parent["rustc_sha256"]:
        raise ValueError("Rust compiler changed")

    with tempfile.TemporaryDirectory() as directory:
        scratch = Path(directory)
        for path in [SOURCE, GAME / "choice.rs", ROOT / "tee/boundary/src/finite_oracle.rs",
                     ROOT / "tee/boundary/src/offer.rs"]:
            target = scratch / path.relative_to(ROOT)
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, target)
        target = scratch / SOURCE.relative_to(ROOT)
        flags = [verus, "--crate-type", "lib", "--num-threads", "1", "--triggers-mode", "silent",
                 "--out-dir", scratch]
        passed = subprocess.run([*flags, "--no-cheating", "--compile", target], check=True, capture_output=True, text=True)
        counts = re.search(r'verification results:: (\d+) verified, 0 errors', passed.stdout)
        if not counts or "partial verification" in passed.stdout:
            raise ValueError(passed.stdout)
        source = target.read_text()
        controls = {"distinct_sockets": "        a != b,\n",
                    "unchanged_return": "        left.observed.returned == right.observed.returned,\n",
                    "separated_view": "        field(f.left.earlier, f.left.deadline.unwrap())\n"
                                      "            != field(f.right.earlier, f.right.deadline.unwrap()),\n"}
        for method, premise in controls.items():
            if source.count(premise) != 1:
                raise ValueError(method)
            target.write_text(source.replace(premise, ""))
            result = subprocess.run([*flags, "--verify-root", "--verify-function", method, target],
                                    capture_output=True, text=True)
            if (result.returncode != 1 or "postcondition not satisfied" not in result.stderr
                    or not re.search(r'verification results:: \d+ verified, 1 errors', result.stdout)):
                raise ValueError(result.stdout + result.stderr)

    return {"schema": "v2-fixed-address-choice-source-obstruction/v1",
            "sources_sha256": {str(path.relative_to(ROOT)): digest(path) for path in inputs},
            "strict_verified_bodies": int(counts[1]), "rejected_missing_premises": list(controls),
            "ordinary_and_cancelled_socket": [ordinary, cancelled],
            "same_socket_source_headers_across_public_profiles": fixed_socket_headers,
            "scope": "Treating the two archived sockets as equal-weight alternatives under one fixed address gives at most one qualified completion. This supplies no deployment law."}


if __name__ == "__main__":
    print(json.dumps(qualify(), indent=2, sort_keys=True))
