"""Stage the byte-pinned arbiter, original native monitor, and joint source."""
from hashlib import sha256
import json
from pathlib import Path
import shutil
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
ARBITER="proof/overlapping-packet-arbiter/evidence.json"
NATIVE="proof/two-client-access-observation/evidence.json"
MONITOR="proof/client-access-monitor/evidence.json"
LOWER="proof/native-overlap-projection/evidence.json"
PINS={ARBITER:"761c237ddfd962349e686110bb53b0b51a19ed8897982ac417f19d4240de9792",
      NATIVE:"5f0262f9761784f5ad9ec22f9f9db1a4420315b6f0c183e148e1d9aec67a4680",
      MONITOR:"8fc599cab1fc8b5120f77cb21cfe16b547df7b37fc4c50305caff5acbc65e5b1",
      LOWER:"0be24b40b0ca72d791e150233b14fd07fa1b39adb93e5e20b198953e483cb4c6"}

def digest(p):
    return sha256(p.read_bytes()).hexdigest()

def must(condition, message):
    if not condition:
        raise ValueError(message)

def check_parents(root):
    records={}
    for name,expected in PINS.items():
        path=root/name
        must(digest(path)==expected,"changed receipt "+name)
        records[name]=json.loads(path.read_bytes())
        for group in ("parents_sha256","inputs_sha256"):
            for source,pin in records[name].get(group,{}).items():
                must(digest(root/source)==pin,"changed input "+source)
    return records

def stage(work,root):
    rows=check_parents(root)
    sys.path.insert(0,str(root/"proof/overlapping-packet-arbiter"))
    import importlib.util
    spec=importlib.util.spec_from_file_location("frozen_arbiter",root/"proof/overlapping-packet-arbiter/build.py")
    parent=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(parent)
    entry=parent.stage(work,root)
    for name,pin in rows[ARBITER]["staged_sha256"].items():
        must(digest(entry.with_name(name))==pin,"changed arbiter stage "+name)
    # The original release only appends a slot. Export this frame condition so an
    # earlier owner's buffered completion keeps its handle during another release.
    text=entry.read_text()
    anchor="ensures final(self).valid(),final(self).preserves_selection(old(self)),\n            id.is_none()"
    must(text.count(anchor)==1,"changed Board::release")
    marker="    pub fn marks(&self)"
    must(text.count(marker)==1,"changed board accessor")
    text=text.replace(marker,"    pub closed spec fn retained_slots(&self, previous:&Self)->bool { forall|j:int| 0<=j<previous.count() ==> #[trigger] self.rows@[j]==previous.rows@[j] }\n"+marker)
    text=text.replace(anchor,"ensures final(self).retained_slots(old(self)),\n            final(self).valid(),final(self).preserves_selection(old(self)),\n            id.is_none()")
    entry.write_text(text)
    for name,source in {
        "graph.rs":root/"proof/client-provider-prefixes/prefix.rs",
        "monitor.rs":root/"proof/client-access-monitor/monitor.rs",
        "projection.rs":root/"proof/native-overlap-projection/projection.rs",
        "queued.rs":HERE/"projection.rs",
    }.items():
        shutil.copyfile(source,entry.with_name(name))
    with entry.open("a") as out:
        out.write("\npub mod graph;\npub mod monitor;\npub mod projection;\npub mod queued;\n")
    from source import extend
    extend(entry)
    return entry
