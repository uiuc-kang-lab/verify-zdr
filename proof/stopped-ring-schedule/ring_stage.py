from pathlib import Path
import hashlib
import importlib.util
import json
import shutil
import sys

HERE = Path(__file__).resolve().parent
PARENT = "proof/stopped-reader-schedule-loss/evidence.json"
BOUNDED = "proof/bounded-committed-reader/evidence.json"

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def module(path):
    sys.path.insert(0,str(path.parent))
    s=importlib.util.spec_from_file_location("original_ring_schedule_article",path)
    m=importlib.util.module_from_spec(s)
    s.loader.exec_module(m)
    return m

def check(ok,why):
    if not ok:
        raise ValueError(why)

def stage(root,work,verus):
    parent=module((root/PARENT).with_name("check.py"))
    p=json.loads((root/PARENT).read_bytes());b=json.loads((root/BOUNDED).read_bytes())
    entry,flags=parent.stage(root,work,verus,parent.read(root,verus),False)
    check(sha(entry)==p["staged_executable_sha256"],"different original stopped schedule")
    for name in ("reader_compare.rs","observer.rs","reader_physical.rs","multiplexed_session_relay.rs"):
        check(sha(entry.with_name(name))==p["common_stage_sha256"][name],"different shared "+name)
    modules={"cursor":root/"proof/stopped-committed-reader/cursor.rs","ring":(root/BOUNDED).with_name("ring.rs"),
             "bounded":(root/BOUNDED).with_name("bounded.rs")}
    with entry.open("a") as out:
        for name,source in modules.items():
            check(sha(source)==b["inputs_sha256"][str(source.relative_to(root))],"different bounded stage "+name)
            shutil.copyfile(source,entry.with_name(name+".rs"))
            out.write(f"\npub mod {name};\n")
        for name in ("drive.rs","transfer.rs","capacity.rs"):
            shutil.copyfile(HERE/name,entry.with_name("current_"+name))
            out.write(f'\ninclude!("current_{name}");\n')
    return parent,entry,flags
