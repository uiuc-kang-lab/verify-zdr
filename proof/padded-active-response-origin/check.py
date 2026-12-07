"""Rebuild the authorized padded response source and the original packet event/coverage lemmas."""
import json
import os
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
STAGE = HERE / "stage.py"
RANK = PROOF / "padded-rank-joint-law/check.py"
DRIVER = PROOF / "padded-vm2-interruption-proof/check.py"
RECEIPTS = ("padded-approved-session", "padded-profile-binding", "padded-client-read", "padded-handler",
            "padded-issued-session", "padded-fixed-read", "padded-delivery-receipt", "padded-channel-operations",
            "packet-authentication-origin", "application-authentication-coverage", "active-record-exchange")
MUTATIONS = [
    ("release_on_wrong_socket", "receive", " || a.2!=slot.owner.2", ""),
    ("open_credits_another_ciphertext", "receive", "let ghost cipher=wire@.skip(4);", "let ghost cipher=wire@.skip(5);"),
    ("substitute_other_private_address", "Released::into_private", "((self.owner.0,self.owner.1),self.bytes)",
     "((self.owner.1,self.owner.0),self.bytes)"),
    ("substitute_handled_record", "prepare", "record.extend_from_slice(&response[..n]);", "record.extend_from_slice(&request[..0]);"),
    ("count_later_send_as_prior_origin", "attribution", "(exists|i:int|0<=i<suffix.len() && matching(#[trigger] suffix[i],r))", "false"),
]


def check(work):
    verifier = Path(os.environ["ZDR_VERUS"]).resolve()
    tools = runpy.run_path(str(RANK))
    driver = runpy.run_path(str(DRIVER))
    sha = tools["sha"]
    identity = tools["tools_identity"](verifier)
    pins = {}
    for name in RECEIPTS:
        receipt = PROOF / name / "evidence.json"
        pins[str(receipt.relative_to(ROOT))] = sha(receipt)
        for path, digest in json.loads(receipt.read_bytes())["inputs_sha256"].items():
            if pins.setdefault(path, digest) != digest:
                raise ValueError(f"conflicting predecessor pin: {path}")
    sources = [*sorted((ROOT / "tee/boundary/src").rglob("*.rs")), RANK, DRIVER, STAGE, HERE / "check.py",
               HERE / "origin.rs", DRIVER.with_name("evidence.json"), ROOT / "scripts/bootstrap.sh",
               PROOF / "padded-packet-submission/evidence.json"]
    for path in sources:
        pins.setdefault(str(path.relative_to(ROOT)), sha(path))

    def validate():
        for path, digest in pins.items():
            if sha(ROOT / path) != digest:
                raise ValueError("input differs: " + path)
    validate()
    boundary, count = driver["boundary"](work, verifier)
    lib = runpy.run_path(str(STAGE))["stage"](work)
    staged = {str(p.relative_to(work)): sha(p) for p in work.rglob("*.rs")}
    flags = [verifier, "--crate-type", "rlib", "--edition=2021", "--rlimit", "50", "--num-threads", "1",
             "--triggers-mode", "silent", "--extern", f"confined_boundary={boundary}/libconfined_boundary.rlib",
             "--import", f"confined_boundary={boundary}/confined_boundary.vir"]
    article = driver["strict"]([*flags, "--no-cheating", "--compile", lib], work)
    target = lib.with_name("origin.rs")
    original = target.read_text()
    rejected = []
    for label, function, old, new in MUTATIONS:
        if original.count(old) != 1:
            raise ValueError("mutation anchor: " + label)
        target.write_text(original.replace(old, new))
        code, output = driver["run"]([*flags, "--verify-only-module", "origin", "--verify-function", function, lib], work)
        error = re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)", output, re.M)
        if (code != 1 or not error or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", output)
                or re.search(r"resource limit|timed out|internal error|^error\[E", output, re.I | re.M)):
            raise ValueError(label + "\n" + output[-4500:])
        rejected.append({"mutation": label, "function": function, "rejection": error[1]})
    target.write_text(original)
    validate()
    game = json.loads((PROOF / "packet-authentication-origin/evidence.json").read_bytes())["game"]
    return {"verified": {"boundary": count, "article": article}, "strict_flags": ["--no-cheating", "--compile"],
            "semantic_controls": rejected, "inputs_sha256": pins, "staged_sha256": staged,
            "packet_game_sha256": game["game_sha256"], "toolchain": identity}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(check(Path(directory)), indent=2, sort_keys=True))
