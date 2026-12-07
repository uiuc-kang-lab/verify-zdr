"""Recheck the source of the one-use Noise channel and the padded stock opener."""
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
PROOF = HERE.parent
ROOT = PROOF.parent
CHANNEL = ROOT / "tee/boundary/src/noise_nk.rs"
OPERATIONS = PROOF / "padded-channel-operations/operations.rs"
SUBMIT = PROOF / "padded-packet-submission"
STOCK = PROOF / "padded-stock-operands"
CODEC = PROOF / "padded-record/codec.rs"


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def replace(body, before, after):
    if body.count(before) != 1:
        raise ValueError(before)
    return body.replace(before, after)


def check(exports, work):
    prior = json.loads((SUBMIT / "evidence.json").read_bytes())
    sources = PROOF / "duplex-traffic-keys"
    numeric_file = sources / "traffic.rs"
    numeric_receipt = sources / "evidence.json"
    numeric_pins = json.loads(numeric_receipt.read_bytes())["inputs_sha256"]
    if digest(numeric_file) != numeric_pins[str(numeric_file.relative_to(ROOT))]:
        raise ValueError(numeric_file)
    for values in [prior["source_sha256"], *(json.loads((d / "evidence.json").read_bytes())["inputs_sha256"]
                                               for d in (STOCK, OPERATIONS.parent))]:
        for file, pin in values.items():
            if digest(ROOT / file) != pin:
                raise ValueError(file)
    verifier = Path(os.environ["ZDR_VERUS"]).resolve()
    for root, pins in ((exports, prior["confined_boundary_exports"]), (verifier.parent, prior["tools_sha256"])):
        for file, pin in pins.items():
            if digest(root / file) != pin:
                raise ValueError(file)
    rustc = Path(subprocess.check_output(["rustup", "which", "rustc"], text=True).strip())
    if digest(rustc) != prior["rustc_sha256"]:
        raise ValueError("rustc")
    files = [CHANNEL, numeric_receipt, OPERATIONS.parent / "evidence.json", STOCK / "evidence.json", SUBMIT / "evidence.json",
             HERE / "channel.in", HERE / "operation.in", HERE / "intact.rs", HERE / "check.py"]
    pins = {str(p.relative_to(ROOT)): digest(p) for p in files}
    src = work / "src"
    src.mkdir()
    (work / "padded-record").mkdir()
    shutil.copyfile(CODEC, work / "padded-record/codec.rs")
    shutil.copyfile(STOCK / "stock.rs", src / "stock.rs")
    shutil.copyfile(HERE / "intact.rs", src / "intact.rs")
    numeric = numeric_file.read_text()
    selected = numeric[numeric.index("pub open spec fn le("):numeric.index("pub open spec fn unchanged<")]
    (src / "numeric.rs").write_text("use vstd::prelude::*;\nverus! {\n" + selected + "}\n")
    lib = src / "lib.rs"
    lib.write_text((SUBMIT / "submission.rs").read_text() +
                   "\npub use confined_boundary::{composition,handshake,freshness};\n"
                   "pub mod noise_nk; pub mod stock; pub mod operations; pub mod intact; pub mod numeric;\n")
    channel = src / "noise_nk.rs"
    marker = "            match result {Ok(n)=>n<=final(plaintext).len()"
    # The prefix contains the original constructor and Channel's Transport and
    # Nonces implementations. Append its original packet-model interpretation.
    source = CHANNEL.read_text()
    start = source.index("pub struct Initiator<P:Primitives>")
    end = source.index("impl<P:Primitives> Channel<P> {\n    /// Concrete interpretation", start)
    channel.write_text(replace(source[:start] + source[end:], marker,
                               (HERE / "channel.in").read_text() + marker))
    op = src / "operations.rs"
    body = replace(OPERATIONS.read_text(),
                   "use confined_boundary::{noise_nk::{Channel,Primitives},composition::clear,records,offer};",
                   "use crate::noise_nk::{Channel,Primitives};use confined_boundary::{composition::clear,records,offer};")
    body = replace(body, '#[path="../padded-record/codec.rs"] mod codec;', "use crate::codec;")
    marker = "        forall|r:Seq<u8>| final(ch).received().len()>old(ch).received().len()"
    op.write_text(replace(body, marker, (HERE / "operation.in").read_text() + marker))
    flags = [verifier, "--import", f"confined_boundary={exports}/confined_boundary.vir", "--extern",
             f"confined_boundary={exports}/libconfined_boundary.rlib", "--num-threads", "1", "--rlimit", "40",
             "--crate-type", "rlib", "--triggers-mode", "silent"]
    def run(extra):
        return subprocess.run([*flags, *extra, lib], cwd=work, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True, timeout=210)
    good = run(["--no-cheating", "--compile"])
    count = re.search(r"^verification results:: (\d+) verified, 0 errors", good.stdout, re.M)
    if good.returncode or not count:
        raise ValueError(good.stdout[-4500:])
    changes = [
        ("reject_eligible_intact_frame", channel, "noise_nk", "open_once", "if used || self.failed || ciphertext.len()<16",
         "if true || used || self.failed || ciphertext.len()<16"),
        ("permit_second_open", channel, "noise_nk", "open_once", "if used || self.failed || ciphertext.len()<16",
         "if self.failed || ciphertext.len()<16"),
        ("discard_authenticated_plaintext", op, "operations", "open",
         "let out=unpack(k,cap,scratch,dest);", "let out=None;"),
        ("refuse_numerical_intact_cipher", src / "numeric.rs", "numeric", "first_packet",
         "if cipher.len() >= 16 && cipher.skip(boundary) == tag(key,encrypted)", "if false"),
        ("return_other_operand", src / "intact.rs", "intact", "operand", "if original{left}else{right}",
         "if original{right}else{left}"),
    ]
    for name, target, module, function, before, after in changes:
        original = target.read_text()
        target.write_text(replace(original, before, after))
        bad = run(["--verify-only-module", module, "--verify-function", function])
        target.write_text(original)
        if bad.returncode != 1 or not re.search(r"^error: (assertion failed|postcondition not satisfied)", bad.stdout, re.M):
            raise ValueError(name + "\n" + bad.stdout[-3000:])
    if any(digest(ROOT / f) != h for f, h in pins.items()):
        raise ValueError("input changed during proof")
    return {"verified": int(count[1]), "inputs_sha256": pins, "rejected_changes": [c[0] for c in changes]}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("exports", type=Path)
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(check(cli.parse_args().exports.resolve(), Path(work)), sort_keys=True, indent=2))
