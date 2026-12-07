"""Recover host-side task lineages from one direct recipient's per-task syscall capture."""
from pathlib import Path
import re


def catalog(rows, parent, client, recipient):
    # Each successfully returned child ID must have one trace, one creator
    # and one lifetime in this epoch. Numeric IDs alone cannot distinguish
    # reuse in a strace -ff file, so a second birth needs a different capture.
    primary = {parent:"adapter", client:"client", recipient:"recipient"}
    if len(primary)!=3 or not primary.keys() <= rows.keys():
        raise ValueError("missing or aliased enrolled process")
    births = {}
    for tid, lines in rows.items():
        for index, line in enumerate(lines):
            if not re.match(r"(?:clone3?|vfork|fork)\(|<\.\.\. (?:clone3?|vfork|fork) resumed>",line):
                continue
            m = re.fullmatch(r"(clone3?|vfork|fork)\((.*)\)\s+= (-?\d+)(?: .*)?",line)
            if not m:
                raise ValueError("incomplete captured process creation")
            call,args,result = m.groups()
            child = int(result)
            if child == -1:
                continue
            if child<=0 or child==parent or child in births:
                raise ValueError("ambiguous captured task lifetime")
            thread = call.startswith("clone") and re.search(r"\bCLONE_THREAD\b",args) is not None
            if child in (client,recipient):
                if thread or tid!=parent:
                    raise ValueError("enrolled process must be a direct process child")
            elif not thread:
                raise ValueError("additional process needs an enrolled role")
            births[child] = tid,index
    if set(births)!=set(rows)-{parent}:
        raise ValueError("task creation and trace inventory disagree")
    roles = {parent:"adapter"}
    waiting = dict(births)
    while waiting:
        available = [child for child,(creator,_) in waiting.items() if creator in roles]
        if not available:
            raise ValueError("task creator graph is disconnected")
        for child in available:
            creator,_ = waiting.pop(child)
            roles[child] = primary.get(child, roles[creator])
    return {tid:(role,births.get(tid)) for tid,role in roles.items()}


def check(directory, parent, client, recipient):
    rows = {}
    for path in Path(directory).glob("checkpoint.timer.*"):
        suffix=path.name.removeprefix("checkpoint.timer.")
        if suffix.isdecimal():
            tid=int(suffix)
            if tid in rows or tid<=0:
                raise ValueError("duplicate trace ID")
            rows[tid]=path.read_text().splitlines()
    return catalog(rows,parent,client,recipient)
