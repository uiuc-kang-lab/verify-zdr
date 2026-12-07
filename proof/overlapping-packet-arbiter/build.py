"""Stage the frozen governed scheduler and its actual issue/return alphabet."""
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
PENDING="proof/pending-packet-activations/evidence.json"
PIN="604c43b98131a1d5275b842e43261c8599438d88539681deeb8d6fd85963a879"


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def pinned(p,expected):
    if digest(p)!=expected:
        raise ValueError(f"changed proof input {p}")


def append(path,code):
    with path.open("a") as out:
        out.write("\n"+code)


def stage(work,root=ROOT):
    pinned(root/PENDING,PIN)
    parent=json.loads((root/PENDING).read_bytes())
    for name,pin in parent["inputs_sha256"].items():
        pinned(root/name,pin)
    sys.path.insert(0,str(root/"proof/pending-packet-activations"))
    from assemble import stage as parent_stage
    entry=parent_stage(work,root)
    for name,pin in parent["staged_sha256"].items():
        pinned(entry.with_name(name),pin)
    # Return rows are already owned by the frozen lower machine. Export its existing
    # invariant through each typed owner so the arbiter can retain both actual cut snapshots.
    for file,impl,owner in (
        ("flight_history.rs","impl<G:HandshakeOracle,P:PublicProjection> FlightHistory<G,P>",None),
        ("first_read_pool.rs","impl<G:HandshakeOracle,P:PublicProjection> ReadPool<G,P>","history"),
        ("flight_sessions.rs","impl<G:HandshakeOracle,P:PublicProjection> Sessions<G,P>","readers"),
        (entry.name,"impl<G:TrafficOracle,P:PublicProjection,H:Digest> Scheduler<G,P,H> where G::Reply:SecondReply","sessions"),
    ):
        body="" if owner is None else f"self.{owner}.completion_ledger();"
        append(entry.with_name(file),f"""verus! {{
{impl} {{
    pub proof fn completion_ledger(&self)
        requires self.valid(),
        ensures crate::pending::calls(self.finished()) == self.ledger(),
    {{ {body} }}
}}
}}""")
    append(entry.with_name("pending.rs"),(HERE/"separation.rs").read_text())
    append(entry,(HERE/"arbiter.rs").read_text())
    append(entry,(HERE/"composing.rs").read_text())
    append(entry,(HERE/"policy.rs").read_text())
    return entry
