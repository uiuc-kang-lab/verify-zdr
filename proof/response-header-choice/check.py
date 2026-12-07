"""Verify the conditional stopped response-header choice theorem."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PARENT = ROOT / "proof/shared-responder-v2/stopped-response-game-evidence.json"
PARENT_SHA = "f0574883e9abb57e934352e71bab7a21e52a5495099187c6eb3722bfe4846e04"
ARTICLE = Path("proof/response-header-choice/choice.rs")
IMPORTS = [Path("tee/boundary/src/finite_oracle.rs"), Path("tee/boundary/src/offer.rs")]
MUTATIONS = {
    "erase_stopped_outcomes_from_score": (
        "stopped_prefix_score", " + (weight(d)-live) * test(None)", ""),
    "treat_the_third_byte_as_constant": (
        "exact_cut", "{ 3 } else { 2 }", "{ 3 } else { 3 }"),
    "use_request_overhead_in_the_response_bucket": (
        "exact_cut", "(a + 26) / 256 == (b + 26) / 256", "(a + 25) / 256 == (b + 25) / 256"),
    "ignore_private_targets_sharing_the_observed_prefix": (
        "Fork::exclusive", "prefix(self.low, self.cut) != prefix(self.high, self.cut)", "true"),
    "discard_exceptional_forks_from_ceiling": (
        "Fork::exclusive", "<= 1 + self.exceptional(p)", "<= 1"),
    "give_both_tickets_the_same_private_choice": (
        "fair_forks", ".push((fork.row(true),w))", ".push((fork.row(false),w))"),
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify(verus):
    if sha(PARENT) != PARENT_SHA:
        raise ValueError("the archived toolchain evidence changed")
    prior = json.loads(PARENT.read_text())
    for name, expected in prior["tools_sha256"].items():
        if sha(verus.parent / name) != expected:
            raise ValueError("different verification dependency " + name)
    rustc = Path(subprocess.check_output(["rustup", "which", "rustc"], text=True).strip())
    if sha(rustc) != prior["rustc_sha256"]:
        raise ValueError("the selected Rust compiler changed")
    source = (ROOT / ARTICLE).read_text()
    with tempfile.TemporaryDirectory(prefix="response-header-choice-") as scratch:
        work = Path(scratch)
        for path in [ARTICLE, *IMPORTS]:
            (work / path).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / path, work / path)
        flags = [verus, "--crate-name", "response_header_choice", "--crate-type", "lib",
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
            if (bad.returncode != 1 or not re.search(r"^verification results:: \d+ verified, 1 errors\b", bad.stdout, re.M)
                    or not re.search(r"error: (assertion failed|postcondition not satisfied)", bad.stdout)
                    or "choice.rs:" not in bad.stdout):
                raise RuntimeError(name + "\n" + bad.stdout)
            rejected.append(name)
    return {
        "schema": "v2-stopped-private-response-choice/v1",
        "parent_tool_record_sha256": PARENT_SHA,
        "source_sha256": {str(p.relative_to(ROOT)): sha(p) for p in [Path(__file__).resolve(),
                           ROOT / ARTICLE, *(ROOT / p for p in IMPORTS)]},
        "tools_sha256": prior["tools_sha256"],
        "rustc_sha256": prior["rustc_sha256"],
        "strict_source_bodies_including_frame_and_finite_law": int(count[1]),
        "rejected_changes": sorted(rejected),
        "test": "One recipient and 1–4 bytes selected before the private bit; absent, short, or differently addressed returns reject.",
        "bound": "real acceptance minus ideal acceptance is at least the certified real acceptance fraction minus (W + E)/(2W).",
        "exception_mass": "E is the weight of uncertified pre-draw ideal forks among total W. Both branches retain each fork's weight even after a stop.",
        "application_premises": [
            "Use the same admissible environment, ex-ante menu and fresh fair private bit in the two independently evaluated laws.",
            "Supply the actual marginals at the same nominated stop for all runs, including earlier refusals and unobserved returns.",
            "A claimed covered live fork must include all permitted initial state, disclosures, public actions and strategy coins through the deadline, and the actual returned sample must follow that one strategy.",
            "Establish the real floor from the same honest completion and returned bytes on that addressed source connection.",
        ],
        "stopped_sample": "Within the guaranteed prefix, the expectation of every test on the nominated complete header or its absence is exactly its two scores weighted by the live and absent mass.",
        "prefix_guarantee": "For body sizes in a previously public [lo,hi], choosing lo matches every reached read through their exact common width. Width is 4 for equal endpoints, 3 within one (body+26)/256 bucket, and 2 otherwise.",
        "deployment_probabilities_supplied": False,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", default=os.environ.get("ZDR_VERUS", "verus"))
    args = parser.parse_args()
    verifier = Path(shutil.which(args.verus) or args.verus).resolve()
    print(json.dumps(verify(verifier), indent=2, sort_keys=True))
