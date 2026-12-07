"""Qualify the padded two-operand reduction over the original primitive model."""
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
TRAFFIC = PROOF / "packet-traffic-privacy"
LOWER = PROOF / "packet-exposed-tester-work"
STOCK = PROOF / "padded-stock-operands"
PACKET = PROOF / "padded-packet-submission"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_pins(directory, pins):
    for name, expected in pins.items():
        if sha(directory / name) != expected:
            raise ValueError(f"Changed input {name}")


def stage(exports, work):
    parent = json.loads((TRAFFIC / "evidence.json").read_bytes())
    stock = json.loads((STOCK / "evidence.json").read_bytes())
    packet = json.loads((PACKET / "evidence.json").read_bytes())
    for pins in (parent["inputs_sha256"], stock["inputs_sha256"], packet["source_sha256"]):
        check_pins(ROOT, pins)
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    check_pins(verus.parent, parent["strict"]["tools_sha256"])
    check_pins(exports, packet["confined_boundary_exports"])

    sys.path.insert(0, str(LOWER))
    spec = importlib.util.spec_from_file_location("lower_work", LOWER / "check.py")
    lower = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(lower)
    lower.stage(ROOT, work)
    flags = [verus, "--no-cheating", "--crate-type", "lib", "--num-threads", "1",
             "--rlimit", "40", "--triggers-mode", "silent"]

    def verify(args, reject=False):
        result = subprocess.run(flags + args, cwd=work, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, timeout=360)
        output = result.stdout
        if reject:
            error = r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)"
            if result.returncode != 1 or not re.search(error, output, re.M):
                raise ValueError(output[-4000:])
            return
        count = re.search(r"^verification results:: (\d+) verified, 0 errors", output, re.M)
        if result.returncode or not count:
            raise ValueError(output[-4000:])
        return int(count[1])

    base = verify(["--crate-name", "privacy_base", "--compile", "--export", "base.vir", "lib.rs"])
    src = work / "src"
    src.mkdir()
    codec = work / "padded-record"
    codec.mkdir()
    shutil.copyfile(PROOF / "padded-record/codec.rs", codec / "codec.rs")
    shutil.copyfile(STOCK / "stock.rs", src / "stock.rs")
    shutil.copyfile(TRAFFIC / "traffic.rs", src / "traffic.rs")
    shutil.copyfile(HERE / "padded.rs", src / "padded.rs")
    (src / "lib.rs").write_text((PACKET / "submission.rs").read_text() +
        "\npub use privacy_base::{blocks,observer,primitive,wire,wire_source,blind,work};\n"
        "pub mod stock; pub mod traffic; pub mod padded;\n")
    deps = ["--extern", f"privacy_base={work}/libprivacy_base.rlib",
            "--import", f"privacy_base={work}/base.vir",
            "--extern", f"confined_boundary={exports}/libconfined_boundary.rlib",
            "--import", f"confined_boundary={exports}/confined_boundary.vir"]
    return verify, deps, base


def check(exports, work):
    verify, deps, base = stage(exports, work)
    count = verify([*deps, "--compile", "src/lib.rs"])
    mutations = {
        "allow_other_width": ("a.plaintext.len()==b.plaintext.len()", "true"),
        "omit_right_prf_term": ("&&& t::dist(a,b)<=t::dist(a,ai)+t::dist(b,bi)",
                                "&&& t::dist(a,b)<=t::dist(a,ai)"),
    }
    target = work / "src/padded.rs"
    original = target.read_text()
    for before, after in mutations.values():
        if original.count(before) != 1:
            raise ValueError(before)
        target.write_text(original.replace(before, after))
        verify([*deps, "src/lib.rs"], reject=True)
    files = [HERE / "check.py", HERE / "padded.rs",
             *(directory / "evidence.json" for directory in (TRAFFIC, LOWER, STOCK, PACKET))]
    return {"verified": {"primitive_base": base, "joined": count},
            "rejected_changes": list(mutations),
            "inputs_sha256": {str(p.relative_to(ROOT)): sha(p) for p in files}}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as scratch:
        print(json.dumps(check(Path(sys.argv[1]).resolve(), Path(scratch)), sort_keys=True, indent=2))
