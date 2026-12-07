"""Import the exact selected shared-rank writer and physical stopping semantics."""
from pathlib import Path
import hashlib
import importlib.util
import json
import sys
import shutil

HERE = Path(__file__).resolve().parent
ENROLL = "proof/total-responder-enrollment/evidence.json"
TCP = "proof/committed-tcp-reader/evidence.json"
PINS = {ENROLL: "bd18b8ca3afe36a4e44072e9138fd784d57670f46f992c27b429cc6856b5ae55",
        TCP: "f4c3617e584b7f0668af6f44854e6973f0155c0bfa885bc21f99cf89b7c56108"}


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def require(ok, why):
    if not ok:
        raise ValueError(why)


def load(name, path):
    sys.path.insert(0, str(path.parent))
    s = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(s)
    s.loader.exec_module(m)
    return m


def typed(entry):
    # Two erased lemmas expose the original fixed-size array across the opaque module boundary.
    for filename, anchor, extra in [
        ("this_generate.rs", "    pub fn address(&self)->(r:Route)",
         "    pub proof fn frame_width(&self) ensures self.bytes().len()==52 {}\n"),
        ("this_emit.rs", "    pub fn enroll(driver:",
         "    pub proof fn frame_width(&self) ensures self.wire().len()==52 {self.flight.frame_width();}\n"),
    ]:
        p = entry.with_name(filename)
        text = p.read_text()
        require(text.count(anchor) == 1, "changed checked width anchor")
        p.write_text(text.replace(anchor, extra+anchor))
    # Positive original Lane::apply(Commit) requires an open queue.
    p = entry.with_name("this_emit.rs")
    text = p.read_text()
    marker = "&&& !gate.state().done() && !old(self).finished() && 0<n"
    require(text.count(marker) == 1, "changed checked commit anchor")
    p.write_text(text.replace(marker, "&&& !l.shut &&"+marker[3:]))


def stage(root, work, v):
    for path, h in PINS.items():
        require(sha(root/path) == h, "changed source "+path)
    pg = load("joined_total_enrollment", (root/ENROLL).with_name("check.py"))
    rd = root/"proof/total-public-rank"
    pg.direct(root, rd)
    entry, flags = pg.stage(root, work, v, rd)
    receipt = json.loads((root/ENROLL).read_bytes())
    require(sha(entry) == receipt["staged_entry"] and sha(entry.with_name("this_emit.rs")) == receipt["staged_writer"],
            "different original writer stage")
    typed(entry)
    with entry.open("a") as f:
        for n in ("reader.rs", "comparison.rs"):
            shutil.copyfile(HERE/n, entry.with_name("feedback_"+n))
            f.write(f'\ninclude!("feedback_{n}");\n')
    return pg, entry, flags
