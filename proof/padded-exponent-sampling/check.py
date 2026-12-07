"""Qualify the three X25519 ticket roles used in the honest ODH population."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(exports, work):
    prior = PROOF / "padded-split-law/check.py"
    spec = importlib.util.spec_from_file_location("split", prior)
    split = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(split)
    lib, inputs = split.stage(exports, work)
    receipt = PROOF / "packet-odh-extract/evidence.json"
    for name, pin in json.loads(receipt.read_bytes())["inputs_sha256"].items():
        if sha(ROOT / name) != pin:
            raise ValueError(name)
    # Include the original Population constructors and its complete local reduction.
    # The following function in that file inserts the result into the global signed sum.
    prob = PROOF / "packet-odh-extract/probability.rs"
    source, marker, _ = prob.read_text().partition("pub proof fn selected(")
    if not marker or source.count(",signed_expression::reported") != 1:
        raise ValueError("different signed expression boundary")
    (work / "probability.rs").write_text(source.replace(",signed_expression::reported", "") + "}\n")
    exp = prob.with_name("experiment.rs")
    shutil.copyfile(exp, work / "experiment.rs")
    accounting = PROOF / "packet-hkdf-prf/accounting.rs"
    shutil.copyfile(accounting, work / accounting.name)
    article = HERE / "tickets.rs"
    target = work / "tickets.rs"
    original = article.read_text()
    target.write_text(original)
    with lib.open("a") as stream:
        stream.write("pub mod accounting; pub mod experiment; pub mod probability; pub mod tickets;\n")
    flags=[os.environ["ZDR_VERUS"], "--no-cheating", "--crate-type", "lib", "--num-threads", "1",
           "--triggers-mode", "silent", "--rlimit", "40", "--import", f"confined_boundary={exports}/confined_boundary.vir",
           "--extern", f"confined_boundary={exports}/libconfined_boundary.rlib"]
    def run():
        return subprocess.run(flags + ["--compile", lib], cwd=work, text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, timeout=360)
    good=run()
    count=re.search(r"^verification results:: (\d+) verified, 0 errors", good.stdout, re.M)
    if good.returncode or not count:
        raise ValueError(good.stdout[-4000:])
    changes={"reverse_static_and_initiator": ("let u=responder*width()+initiator", "let u=initiator*width()+responder"),
             "reuse_initiator_for_ephemeral": ("(g.dh)(exponent(ephemeral),powers.0)", "(g.dh)(exponent(initiator),powers.0)")}
    for label, (before, after) in changes.items():
        if original.count(before)!=1:
            raise ValueError(label)
        target.write_text(original.replace(before,after))
        bad=run()
        if bad.returncode!=1 or not re.search(r"^error: (postcondition not satisfied|assertion failed)",bad.stdout,re.M):
            raise ValueError(label+bad.stdout[-2500:])
    inputs += [prior, receipt, exp, prob, accounting, article, HERE/"check.py"]
    return {"verified":int(count[1]), "rejected_changes":list(changes),
            "inputs_sha256":{str(p.relative_to(ROOT)):sha(p) for p in inputs}}


if __name__=="__main__":
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(check(Path(sys.argv[1]).resolve(),Path(work)),sort_keys=True,indent=2))
