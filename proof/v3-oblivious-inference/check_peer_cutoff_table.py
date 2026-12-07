"""Bind the same-state parent and notifier schedules to enrolled visit tables."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from struct import pack

from check_dispatcher_parent_table import render_schedule

TABLE = Path(__file__).with_name("peer_cutoff_table.rs")
PINS = {
    "creator": (3360, "381b07d551d25575f50e02a75078b3b3f6b42dac4da0a2af4e09c161fa6f99f9"),
    "trampoline": (6, "b7cf99bddb31fcbcc1c9d731ae8f59571bcf241b3bbe567ad060ce0c079ae428"),
    "latch": (392, "82fdcb097de94fef21fc17a9a50ac52d76d26b4bf6641a24cf8a38f4fc032e71"),
    "notification": (4646, "5762c17cdc518ced84b5cd78a8c46ecf4bb84bdba7fd926cf5c327d1dc388ae9"),
    "sent": (204, "befea1f2c168629f9bc80a44b1528a34b5f02beab05aa6be85dd56c57744f15c"),
}


def render(records):
    paths = dict(records)
    paths["sent"] = records["notification"][-204:]
    paths["notification"] = records["notification"][:-204]
    modules = []
    for name, (length, digest) in PINS.items():
        pcs = paths[name]
        if len(pcs) != length or sha256(b"".join(pack("<Q", pc) for pc in pcs)).hexdigest() != digest:
            raise ValueError(f"different enrolled {name} path")
        # The successful send/close table is already part of notification_release.
        if name != "sent":
            modules.append("pub mod " + name + " {\n" + render_schedule(pcs, Path(__file__).name) + "}")
    return "\n".join(modules) + "\n"


def validate(records):
    if render(records) != TABLE.read_text():
        raise ValueError("different publication-to-observer tables")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pcs", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    records = json.loads(args.pcs.read_bytes())
    if args.write:
        TABLE.write_text(render(records))
    else:
        validate(records)
