"""Bind the worker and coordinator publication visits to their physical cut tables."""
from hashlib import sha256
from pathlib import Path
from struct import pack

from check_dispatcher_parent_table import render_schedule

TABLE=Path(__file__).with_name("worker_publication_table.rs")


def render(traces):
    pins={"worker":(253,"e1a691ab28812422252d22bae5a9661630bd9b2800452dae6dc07429f68cc403"),
          "parent":(392,"82fdcb097de94fef21fc17a9a50ac52d76d26b4bf6641a24cf8a38f4fc032e71"),
          "dispatch":(204,"befea1f2c168629f9bc80a44b1528a34b5f02beab05aa6be85dd56c57744f15c")}
    paths={}
    for role,(length,digest) in pins.items():
        path=[pc for pc,_,_ in traces[role]]
        if len(path)!=length or sha256(b"".join(pack("<Q",pc) for pc in path)).hexdigest()!=digest:
            raise ValueError(f"different {role} publication schedule")
        paths[role]=path
    split=paths["parent"].index(0xa789f5)
    if split!=123 or paths["parent"].count(0xa789f5)!=1:
        raise ValueError("different worker scheduling boundary")
    modules=[]
    for key,path in (("before",paths["parent"][:split]),("worker",paths["worker"]),
                     ("after",paths["parent"][split:])):
        modules.append("pub mod "+key+" {\n"+render_schedule(path,Path(__file__).name)+"}")
    return "\n".join(modules)+"\n"


def validate(traces):
    if render(traces)!=TABLE.read_text():
        raise ValueError("different publication tables")
