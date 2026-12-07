"""Attach the original scheduler's independently allocated public receipt endpoints."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
INPUTS = ("stage_original_recipient.py", "original_recipient.rs")
BODIES = 20

def attach(root):
    target = root.with_name("original_recipient.rs")
    if target.exists():
        raise ValueError("original recipient module already exists")
    target.write_bytes((HERE/"original_recipient.rs").read_bytes())
    with root.open("a") as stream:
        stream.write("\n#[path=\"original_recipient.rs\"] pub mod original_recipient;\n")
