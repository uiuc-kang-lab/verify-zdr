"""Add proof-only collectors to the types that journal returned public and private calls."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
INPUTS = ("stage_returned_arms.py", "returned_arm_turn.rs.in", "returned_arm_row.rs.in")
DELTAS = {"independent_private": 2, "mixed_receipt": 3}

def attach(nodes):
    for crate, name, article in (
        ("independent_private", "independent_private_rounds.rs", "returned_arm_turn.rs.in"),
        ("mixed_receipt", "mixed_observer.rs", "returned_arm_row.rs.in"),
    ):
        target = nodes[crate][0].with_name(name)
        with target.open("a") as stream:
            stream.write("\n" + (HERE / article).read_text() + "\n")
