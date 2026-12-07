"""Verify the experimental padded packet challenge operands."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PARENT = ROOT / "proof/shared-responder-v2/stopped-response-game-evidence.json"
PARENT_SHA = "f0574883e9abb57e934352e71bab7a21e52a5495099187c6eb3722bfe4846e04"
ARTICLE = Path("proof/padded-packet-submission/submission.rs")
IMPORTS = [Path("proof/padded-record/codec.rs")]
MANIFEST = ROOT/"proof/shared-responder-v2/late-private-qualified-exports.json"
PACKET = ROOT/"proof/noise-packets"
MUTATIONS = {
    "send_private_record_in_dummy_arm": ("submit", "(left,right)", "(left.clone(),left)"),
    "forget_response_direction": ("dummy", "let record=if is_response", "let record=if false"),
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify(verus, exports):
    sys.path.insert(0,str(PACKET))
    from prepare_dummy_game import generate
    game = generate()
    report = json.loads((PACKET/'length-dummy-evidence.json').read_bytes())
    if hashlib.sha256(game.encode()).hexdigest()!=report['packet']['game_sha256']:
        raise ValueError("different generated packet game")
    for line in [
        "if counter = counter_0 && Zero(plaintext_0) = Zero(plaintext_1) then",
        "get sent_counters(=side_index, =counter) in preparemsgfail else",
        "let plaintext = if_fun(secret_bit_I, plaintext_0, plaintext_1) in",
        "prepare_msg((context,is_initiator, i_N_init_parties), secret_bit_I, plaintext_data_0, plaintext_data_1, counter, T_i_send)",
        "prepare_msg((context,is_responder, i_N_resp_parties), secret_bit_R, plaintext_0, plaintext_1, counter, T_r_send)",
        "equation forall bytes:bitstring; Zero(dummy_request(Zero(bytes))) = Zero(bytes).",
        "equation forall bytes:bitstring; Zero(dummy_response(Zero(bytes))) = Zero(bytes).",
        "let plaintext_data_1 = if_fun(use_original, plaintext_data_0, dummy_request(Zero(plaintext_data_0))) in",
        "let plaintext_1 = if_fun(use_original, plaintext_0, dummy_response(Zero(plaintext_0))) in",
    ]:
        if game.count(line)!=1:
            raise ValueError(line)
    codec_receipt=json.loads((ROOT/"proof/padded-record/evidence.json").read_bytes())
    if sha(ROOT/IMPORTS[0])!=codec_receipt["codec_sha256"]:
        raise ValueError("different experimental codec")
    export_pins=json.loads(MANIFEST.read_bytes())
    for name in ["confined_boundary.vir","libconfined_boundary.rlib"]:
        if sha(exports/name)!=export_pins[name]:
            raise ValueError(name)
    if sha(PARENT) != PARENT_SHA:
        raise ValueError("the archived toolchain evidence changed")
    prior = json.loads(PARENT.read_text())
    for name, expected in prior["tools_sha256"].items():
        if sha(verus.parent / name) != expected:
            raise ValueError("different verification dependency " + name)
    rustc = Path(subprocess.check_output(["rustup", "which", "rustc"], text=True).strip())
    if sha(rustc) != prior["rustc_sha256"]:
        raise ValueError("the selected Rust compiler changed")
    sources = [Path(__file__).resolve(), ROOT / ARTICLE, *(ROOT / p for p in IMPORTS),MANIFEST,PACKET/"length-dummy-evidence.json",ROOT/"tee/boundary/src/packet_game.rs",ROOT/"proof/padded-record/evidence.json"]
    source_hashes = {str(p.relative_to(ROOT)): sha(p) for p in sources}
    source = (ROOT / ARTICLE).read_text()
    with tempfile.TemporaryDirectory(prefix="padded-packet-submission-") as scratch:
        work = Path(scratch)
        for path in [ARTICLE, *IMPORTS]:
            (work / path).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / path, work / path)
        flags = [verus,"--import",f"confined_boundary={exports}/confined_boundary.vir","--extern",f"confined_boundary={exports}/libconfined_boundary.rlib", "--crate-name", "padded_packet_submission", "--crate-type", "lib",
                 "--num-threads", "1", "--triggers-mode", "silent", "--out-dir", work]

        def run(extra):
            return subprocess.run([*flags, *extra, work / ARTICLE], cwd=work,
                                  env=dict(os.environ, VERUS_Z3_PATH=str(verus.parent / "z3")), stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, text=True, timeout=180)

        good = run(["--no-cheating", "--compile"])
        count = re.search(r"^verification results:: (\d+) verified, 0 errors$", good.stdout, re.M)
        if good.returncode or not count or "partial verification" in good.stdout:
            raise RuntimeError(good.stdout)
        rejected = []
        for name, (target, old, new) in MUTATIONS.items():
            if source.count(old) != 1:
                raise ValueError("ambiguous mutation " + name)
            (work / ARTICLE).write_text(source.replace(old, new))
            bad = run(["--verify-root", "--verify-function", target])
            if (bad.returncode != 1 or not re.search(r"^verification results:: \d+ verified, [1-9]\d* errors?\b", bad.stdout, re.M)
                    or not re.search(r"error: (assertion failed|postcondition not satisfied|precondition not satisfied)", bad.stdout)
                    or "submission.rs:" not in bad.stdout):
                raise RuntimeError(name + "\n" + bad.stdout)
            rejected.append(name)
    if any(sha(ROOT / name) != expected for name, expected in source_hashes.items()):
        raise ValueError("source changed during verification")
    return {
        "schema": "experimental-padded-packet-submission/v1",
        "authenticated_packet_game_sha256": report["packet"]["game_sha256"],
        "confined_boundary_exports": {name:export_pins[name] for name in ["confined_boundary.vir","libconfined_boundary.rlib"]},
        "parent_tool_record_sha256": PARENT_SHA,
        "source_sha256": source_hashes,
        "tools_sha256": prior["tools_sha256"],
        "rustc_sha256": prior["rustc_sha256"],
        "strict_source_bodies": int(count[1]),
        "rejected_changes": sorted(rejected),

    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exports",type=Path)
    parser.add_argument("--verus", default=os.environ.get("ZDR_VERUS", "verus"))
    args = parser.parse_args()
    verifier = Path(shutil.which(args.verus) or args.verus).resolve()
    print(json.dumps(verify(verifier,args.exports.resolve()), indent=2, sort_keys=True))
