"""Verify the request-loop correspondence against the qualified worker roster."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(boundary, roster, work):
    proof = ROOT / "proof"
    service = proof / "padded-service-request-read/evidence.json"
    graph = proof / "padded-worker-population/evidence.json"
    exports = proof / "padded-roster-v2/roster-exports.json"
    tools = proof / "padded-packet-submission/evidence.json"
    record = json.loads(exports.read_bytes())
    if sha(graph) != record["parent"]:
        raise ValueError("roster receipt has changed")
    for receipt in [graph, service]:
        for name, pin in json.loads(receipt.read_bytes())["inputs_sha256"].items():
            if sha(ROOT / name) != pin:
                raise ValueError(name)
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    for name, pin in json.loads(tools.read_bytes())["tools_sha256"].items():
        if sha(verus.parent / name) != pin:
            raise ValueError(name)
    command = [str(verus), "--crate-type", "lib", "--num-threads", "1", "--rlimit", "30",
               "--triggers-mode", "silent", "-L", f"dependency={boundary}", "-L", f"dependency={roster}"]
    for crate, spec, folder in [("confined_boundary", "confined_boundary", boundary),
                                ("roster", "roster", roster), ("privacy_base", "base", roster)]:
        for flag, name in [("--extern", f"lib{crate}.rlib"), ("--import", f"{spec}.vir")]:
            path = folder / name
            if sha(path) != record["exports"][name]:
                raise ValueError(name)
            command.extend([flag, f"{crate}={path}"])
    article = HERE / "fragments.rs"
    source = article.read_text()
    target = work / article.name

    def verify(body, flags):
        target.write_text(body)
        return subprocess.run([*command, *flags, target], cwd=work, capture_output=True,
                              text=True, timeout=180)

    good = verify(source, ["--no-cheating", "--compile"])
    count = re.search(r"^verification results:: (\d+) verified, 0 errors$", good.stdout, re.M)
    if good.returncode or not count:
        raise ValueError(good.stdout + good.stderr)
    mutations = [
        ("treat_short_success_as_frame_end", "fragment", "a==r::Answer::Bytes(b,false)",
         "a==r::Answer::Bytes(b,b.len()<c.capacity)"),
        ("resume_after_returned_eof", "left_loop", "&& !s[i].stopped &&", "&&"),
        ("reverse_arriving_fragments", "from_streams", "{b+tail}", "{tail+b}"),
    ]
    for label, function, old, new in mutations:
        if source.count(old) != 1:
            raise ValueError(label)
        failed = verify(source.replace(old, new), ["--verify-root", "--verify-function", function])
        output = failed.stdout + failed.stderr
        if (failed.returncode != 1 or not re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)", output, re.M)
                or re.search(r"error\[E|resource limit|timed out|internal error", output, re.I)):
            raise ValueError(label + "\n" + output)
    return {"verified": int(count[1]), "rejected_changes": [m[0] for m in mutations],
            "inputs_sha256": {str(p.relative_to(ROOT)): sha(p) for p in
                              [tools, graph, service, exports, article, Path(__file__).resolve()]}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("boundary", type=Path)
    parser.add_argument("roster", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(args.boundary.resolve(), args.roster.resolve(), Path(tmp)), indent=2, sort_keys=True))
