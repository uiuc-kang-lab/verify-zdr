"""Rebuild and bind the returned-participant and weighted-model proof universes."""
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import shutil

HERE = Path(__file__).resolve().parent
BASE = "eed4b4267a0007a36b50205a42988f1b7a04919e"
RETURNED = "proof/returned-header-bank/evidence.json"
HEADER = "proof/issued-header-transfer/evidence.json"
SLOTS = "proof/interleaved-issued-application/evidence.json"
MODEL = "proof/issued-model-handler/evidence.json"
LAW = "proof/joint-workload-refinement/evidence.json"
PINS = {
    RETURNED: "d756b82018b0e7269bd34be6803e5701549bbfdc1541e5bb920277be0030d67c",
    HEADER: "5269699926d0ab1701cea0b04713cb5612076e6d03a5aa1f0235c1899ed4005c",
    SLOTS: "bd81d8f911e691e536085ee113248a5e6a63ce9e4cc3a595788bfeb80cbe5c0b",
    MODEL: "725e896f3b168fc3f8d8228a7c18106a3e13bbe6e48313072d4f910b6d8ddd18",
    LAW: "59ecb3ba605ec3074ea099af4521b5c6128db60c4252dab85ed83d4b2cf6232b",
}
MODULES = "relay joint dispatch endpoint physical returned_journal tape capture bank_view portable adjacent driver".split()


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def table(path):
    return {p.name:sha(p) for p in sorted(path.glob("*.rs"))}


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def parents(root, law_root):
    evidence = {}
    for key, expected in PINS.items():
        path = (law_root if key == LAW else root) / key
        if sha(path) != expected:
            raise ValueError("wrong immutable parent " + key)
        evidence[key] = json.loads(path.read_bytes())
    for key in (HEADER, SLOTS):
        for field in ("images","rustc_sha256","tools_sha256"):
            if evidence[RETURNED][field] != evidence[key][field]:
                raise ValueError(f"different {key} {field}")
    return evidence


def returned_source(root, temp, verifier, evidence):
    parent = load("actual_returned_source", (root/RETURNED).with_name("check.py"))
    temp.mkdir()
    entry, _, _ = parent.stage(root, temp, verifier)
    if table(entry.parent) != evidence[RETURNED]["staged_sha256"]:
        raise ValueError("returned parent differs before composition")
    return entry.parent


def narrow(source, start, end):
    if source.count(start) != 1 or source.count(end) != 1:
        raise ValueError("ambiguous frozen declaration " + start)
    return source[source.index(start):source.index(end)]


def participant(root, law_root, work, verifier, evidence):
    source = returned_source(root, work/"original-returned", verifier, evidence)
    out = work/"participant"
    out.mkdir()
    bridge = ((law_root/LAW).with_name("bridge.rs")).read_text()
    common = narrow(bridge, "#[verifier::reject_recursive_types(V)]\npub struct Common<V>", "pub open spec fn project")
    bank = narrow(bridge, "pub struct Bank<V,", "pub struct Cell<B>")
    prefix = ("use vstd::prelude::*;\nuse confined_boundary::{noise_nk::Primitives,nitro_client::Initiator};\n"
              "use crate::{dispatch::{Public,Action,Event,Board,world},joint as j};\nverus! {\n")
    (out/"bank_view.rs").write_text(prefix + common + bank + "}\n")
    for name in MODULES + ["joint_routing", "finite_oracle"]:
        if name == "bank_view":
            continue
        filename = name + ".rs"
        local = HERE/filename
        shutil.copyfile(local if local.exists() else source/filename, out/filename)
    ep = out/"endpoint.rs"
    original = ep.read_text()
    if not original.endswith("}\n}\n"):
        raise ValueError("unexpected endpoint closing scope")
    ep.write_text(original[:-2] + (HERE/"active.rs").read_text() + "}\n")
    entry = out/"lib.rs"
    entry.write_text("extern crate alloc;\npub use confined_boundary::{bridge,composition,effects,header,"
                     "header_source,header_lockstep,nitro_client,noise_nk,stream};\n" +
                     "".join(f"pub mod {name};\n" for name in MODULES))
    return entry


def workload(root, law_root, work, evidence):
    stage = load("actual_workload_stage", (law_root/LAW).with_name("stage.py"))
    out = work/"workload"
    out.mkdir()
    parent, entry = stage.stage(root, out)
    if table(out) != evidence[LAW]["staged_sha256"]:
        raise ValueError("workload parent differs before composition")
    for name in ("portable.rs", "population.rs"):
        shutil.copyfile(HERE/name, out/name)
    with entry.open("a") as f:
        f.write("pub mod bank_view{pub use crate::bridge::{Bank,Common};}\npub mod portable;pub mod population;\n")
    return parent, entry
