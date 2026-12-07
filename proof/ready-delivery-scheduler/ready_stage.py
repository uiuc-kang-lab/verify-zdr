"""Extend the pinned FIFO stage with a separate two-ready delivery policy."""
import json
import sys
from hashlib import sha256
from pathlib import Path

HERE=Path(__file__).resolve().parent
PARENT="proof/streaming-fifo-scheduler/evidence.json"
PIN="19f17c6290d6644f1e462f72484e5fe2ff28cedc014e87a241c6baa4e5616552"

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def check_pin(path,h):
    if digest(path)!=h:
        raise ValueError(f"changed proof input {path}")

def stage(root,work):
    check_pin(root/PARENT,PIN)
    old=json.loads((root/PARENT).read_bytes())
    for name,h in old["inputs_sha256"].items():
        check_pin(root/name,h)
    sys.path.insert(0,str((root/PARENT).parent))
    from fifo_stage import stage as before
    entry=before(root,work)
    check_pin(entry,old["staged_entry_sha256"])
    with entry.open("a") as out:
        for name in ("policy.rs","controller.rs"):
            out.write("\n"+(HERE/name).read_text())
    return entry
