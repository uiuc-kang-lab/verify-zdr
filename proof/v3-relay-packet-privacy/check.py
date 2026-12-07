"""Replay the four-packet reduction against the V3 boundary compiler export."""
import argparse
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
V3 = PROOF / "v3-oblivious-inference"


def verify(work, args, reject=False):
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    cmd = [verus, "--crate-type", "lib", "--no-cheating", "--triggers-mode", "silent",
           "--rlimit", "40", *args]
    process = subprocess.run(cmd, cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    result = process.stdout
    if reject:
        if process.returncode != 1 or not re.search(r"^error: (postcondition not satisfied|assertion failed|precondition not satisfied)", result, re.M):
            raise RuntimeError(result)
    elif process.returncode or not re.search(r"verification results:: \d+ verified, 0 errors", result):
        raise RuntimeError(result)
    return result


def stage(work, exports):
    evidence = json.loads((PROOF / "packet-traffic-privacy/evidence.json").read_text())
    for name, pin in evidence["strict"]["tools_sha256"].items():
        if hashlib.sha256((Path(os.environ["ZDR_VERUS"]).resolve().parent / name).read_bytes()).hexdigest() != pin:
            raise ValueError(name)
    lower = PROOF / "packet-exposed-tester-work"
    sys.path.insert(0, str(lower))
    spec = importlib.util.spec_from_file_location("packet_work", lower / "check.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    module.stage(ROOT, work)
    print(verify(work, ["--crate-name", "privacy_base", "--compile", "--export", "base.vir", "lib.rs"]), flush=True)
    src = work / "src"
    src.mkdir()
    (work / "padded-record").mkdir()
    shutil.copy(PROOF / "padded-record/codec.rs", work / "padded-record")
    for directory, source in [("padded-stock-operands", "stock"), ("packet-traffic-privacy", "traffic"),
                              ("padded-traffic-privacy", "padded"), ("padded-selected-send", "selected"),
                              ("padded-duplex-privacy", "duplex"), ("packet-hkdf-prf", "reduction"),
                              ("padded-split-law", "split_law"), ("padded-split-traffic", "traffic_keys"),
                              ("padded-split-traffic", "comparison")]:
        shutil.copy(PROOF / directory / (source + ".rs"), src)
    with (src / "selected.rs").open("a") as selected:
        selected.write((HERE / "operands.rs").read_text())
    for name in ["private_fixed_relay", "serial_service_proxy", "signed_receipt_order", "relay_wire_release"]:
        shutil.copy(V3 / (name + ".rs"), src)
    shutil.copy(HERE / "application.rs", src)
    shutil.copy(HERE / "transfer.rs", src)
    shutil.copy(HERE / "capture.rs", src)
    shutil.copy(HERE / "split.rs", src)
    shutil.copy(HERE / "receipt.rs", src)
    shutil.copy(HERE / "nested.rs", src)
    reconstruction = (V3 / "wire_count_reconstruction.rs").read_text()
    released = reconstruction.split("pub struct Released<G>", 1)[1].split("pub open spec fn bare", 1)[0]
    (src / "lib.rs").write_text((PROOF / "padded-packet-submission/submission.rs").read_text() + """
pub use privacy_base::{blocks,observer,primitive,wire,wire_source,blind,work};
pub mod stock; pub mod traffic; pub mod padded; pub mod selected; pub mod duplex;
pub use confined_boundary::{challenge_sampling as finite, noise_nk as noise};
pub mod reduction; pub mod split_law; pub mod traffic_keys; pub mod comparison;
pub mod private_fixed_relay;
pub mod host_counter_partition { pub use crate::private_fixed_relay as submission; }
pub mod signed_receipt_order;
pub mod receipt_time_profile { pub use crate::signed_receipt_order as signed; }
pub mod reconstruction { use vstd::prelude::*; verus! { pub struct Released<G>""" + released + """} }
pub mod relay_wire_release;
pub mod application;
""")
    return ["--extern", f"privacy_base={work}/libprivacy_base.rlib", "--import", f"privacy_base={work}/base.vir",
            "--extern", f"confined_boundary={exports}/libconfined_boundary.rlib",
            "--import", f"confined_boundary={exports}/boundary.vir"]


def check(work, exports):
    deps = stage(work, exports)
    args = [*deps, "src/lib.rs"]
    print(verify(work, args), flush=True)
    mutations = [
        ("nested", "let done=k::wire((p.finish)(q,service),a,outer.1);",
         "let done=k::wire((p.finish)(q,service),a,outer.0);"),
        ("receipt", "D::digest(response.skip(4))", "D::digest(response)"),
        ("split", "f::sum(s::width(),|i:nat|c::cost(w.mac,view(w,obs,outer,i)))", "0nat"),
        ("capture", "b.read.len()>0 ==> a.sent.len()==a.wire.len()", "true"),
        ("transfer", "else if v.extras.receipts!=m.extras.receipts {Some(Reason::Receipt)}", ""),
        ("application", "residual(w,obs,true)+residual(w,obs,false),", "residual(w,obs,false),"),
    ]
    for module, before, after in mutations:
        path = work / "src" / (module + ".rs")
        source = path.read_text()
        if source.count(before) != 1:
            raise ValueError(before)
        path.write_text(source.replace(before, after))
        verify(work, args, reject=True)
        path.write_text(source)
        print(f"rejected {module}: {before}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exports", type=Path)
    options = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory), options.exports.resolve())
