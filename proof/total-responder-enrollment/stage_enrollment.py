"""Join two pinned sources and expose the original initial cursor by specification only."""
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
GEN = "proof/generated-responder-commit/evidence.json"
RANK = "proof/total-public-rank/evidence.json"
GEN_PIN = "fe81874fc1f5cb8bcc3b3a901a6d06a5052ecd8690551c345ba184963e885f7e"
RANK_PIN = "f03940b8f2127348eda64ba65dc5abb575e11ac27970273e9efe345974f1a992"


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def require(ok, why):
    if not ok:
        raise ValueError(why)


def load(name, path):
    sys.path.insert(0, str(path.parent))
    spec = importlib.util.spec_from_file_location(name, path)
    obj = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj


def once(s, a, b):
    require(s.count(a) == 1, "original Setup API changed")
    return s.replace(a, b)


def refinement(text):
    # Neither receive nor new gets a new statement. The public accessor is fully erased.
    a = '    pub closed spec fn admitted(&self)->bool {'
    b = '    pub closed spec fn ticket(&self)->u32 {self.draw}\n'+a
    c = 'ensures cfg.ready(),cfg.context()'
    d = 'ensures cfg.ticket()==draw,cfg.ready(),cfg.context()'
    e = '(w.owner(),w.destination(),w.plan())==self.context()'
    f = e+' && w.location()==(0usize,self.context().2.total,(self.ticket()%self.context().2.total) as u32)'
    changed = once(once(once(text, a, b), c, d), e, f)
    require(once(once(once(changed, f, e), d, c), b, a) == text, "unaccounted original-program edit")
    return changed


def stage(root, work, v, rank_dir):
    require(sha(root/GEN) == GEN_PIN, "different generated Noise writer")
    gen = json.loads((root/GEN).read_bytes())
    parent = load("enrollment_noise_stage", (root/GEN).with_name("gen_stage.py"))
    entry, flags = parent.stage(root, work, v)
    staged = {p.name: sha(p) for p in entry.parent.glob("*.rs")}
    require(staged == gen["staged_sha256"], "different verified generated FIFO stage")
    emitter = entry.with_name("this_emit.rs")
    emitter.write_text(refinement(emitter.read_text()))
    shutil.copyfile(rank_dir/"rank.rs", entry.with_name("wide_rank.rs"))
    shutil.copyfile(HERE/"enrollment.rs", entry.with_name("total_enrollment.rs"))
    with entry.open("a") as out:
        out.write('\ninclude!("wide_rank.rs");\ninclude!("total_enrollment.rs");\n')
    return entry, flags
