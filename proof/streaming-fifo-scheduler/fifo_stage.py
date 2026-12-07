"""Stage the frozen arbiter and check its original obligations with the FIFO controller."""
import json
import sys
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
PARENT = "proof/overlapping-packet-arbiter/evidence.json"
PARENT_SHA = "761c237ddfd962349e686110bb53b0b51a19ed8897982ac417f19d4240de9792"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def pin(path, expected):
    if digest(path) != expected:
        raise ValueError(f"changed input {path}")


def stage(root, work):
    pin(root / PARENT, PARENT_SHA)
    parent = json.loads((root / PARENT).read_bytes())
    for name, h in parent["inputs_sha256"].items():
        pin(root / name, h)
    sys.path.insert(0, str((root / PARENT).parent))
    from build import stage as assemble
    entry = assemble(work, root)
    for name, h in parent["staged_sha256"].items():
        pin(entry.with_name(name), h)
    # Expose the original release implementation's preservation of all older rows.
    text = entry.read_text()
    anchor = "id matches Some(i) ==> i==old(self).count() && final(self).count()==i+1"
    if text.count(anchor) != 1:
        raise ValueError("ambiguous release contract")
    text = text.replace(anchor, anchor +
        "\n                && final(self).kept_old_rows(old(self))")
    push = "        self.rows.push(row);\n        proof {"
    if text.count(push) != 1:
        raise ValueError("ambiguous release proof anchor")
    text = text.replace(push, push +
        "\n            assert(self.rows@.take(i as int) =~= old(self).rows@);")
    text += """
verus! {
impl<'a,R> Board<'a,R> {
    pub closed spec fn kept_old_rows(&self,before:&Self) -> bool {
        self.rows@.take(before.count() as int)==before.rows@
    }
}
}
"""
    for name in ("fifo.rs", "controller.rs"):
        text += "\n" + (HERE / name).read_text()
    entry.write_text(text)
    return entry
