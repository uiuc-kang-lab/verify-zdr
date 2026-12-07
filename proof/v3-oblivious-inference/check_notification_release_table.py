"""Bind exact parent and dispatcher release schedules to checked-in Verus tables."""
from hashlib import sha256
from pathlib import Path
from struct import pack
from check_dispatcher_parent_table import render_schedule

TABLE=Path(__file__).with_name("notification_release_table.rs")
CASES=(
    ("coordinator","coordinator",392,"fc1cbad851de7ae3fbe7c3d10af97d77dc3906f62b71edb070fd22e9f943859c",
     {196:0xdb8e8c,390:0xa78ab5,391:0xa78aba}),
    ("2","empty",704,"38a82b0fdd2565d06c038701de89c01ddbbbe9238aa07e0a8a59b83c6bfd259b",
     {61:0xa7eece,681:0xdb8e8c,703:0xa7ef66}),
    ("0","published",204,"befea1f2c168629f9bc80a44b1528a34b5f02beab05aa6be85dd56c57744f15c",
     {61:0xa7eece,112:0xdb8e8c,113:0xdb8e8e,181:0xdb8e8c,203:0xa7ef66}),
)


def render(traces):
    if traces["0"]!=traces["1"]:
        raise ValueError("published values have different PC/address traces")
    modules=[]
    for key,module,count,digest,landmarks in CASES:
        pcs=[pc for pc,_,_ in traces[key]]
        if len(pcs)!=count or sha256(b"".join(pack("<Q",pc) for pc in pcs)).hexdigest()!=digest:
            raise ValueError(f"different {module} native schedule")
        if any(pcs[i]!=pc for i,pc in landmarks.items()):
            raise ValueError(f"different {module} syscall or return site")
        lines=render_schedule(pcs,"check_notification_release_table.py").splitlines()[:-1]
        lines+=["pub proof fn boundaries()","    ensures "+", ".join(f"pcs()[{i}]==0x{pc:x}" for i,pc in landmarks.items())+",",
                "{ length(); }","}"]
        modules.append("pub mod "+module+" {\n"+"\n".join(lines)+"\n}")
    return "\n".join(modules)+"\n"


def validate(traces):
    if render(traces)!=TABLE.read_text():
        raise ValueError("different notification release proof table")
