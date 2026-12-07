"""Bind seven native scalar libc PC schedules into the physical tokenizer replay."""
import argparse
import hashlib
import json
from pathlib import Path

TABLE = Path(__file__).with_name("prepare_scalar_pcs.rs")
DIGEST = "8bde3422c6e7a22a6b66f431ecaf555a4c17f0590ea449c50f00021ae0cb351d"


def render(data):
    encoded = json.dumps(data, sort_keys=True, separators=(",", ":")).encode()
    if hashlib.sha256(encoded).hexdigest() != DIGEST:
        raise ValueError("different native scalar libc schedules")
    return render_table(data,0xdc6000,"//! From check_prepare_complete_count.py --libc-pcs, via check_prepare_scalar_pcs.py.")


def render_table(data,lowest,header):
    lines = [header,
             "use vstd::prelude::*;", "verus! {",
             "pub open spec fn known(fee:nat)->bool {",
             "    " + " || ".join(f"fee=={fee}" for fee in sorted(map(int, data))), "}",
             "pub closed spec fn pcs(fee:nat)->Seq<u64> {", "    match fee as u64 {"]
    for fee in sorted(map(int, data)):
        pcs = data[str(fee)]
        if len(pcs) != fee or any(type(pc) is not int or not lowest <= pc < 0xdc8900 for pc in pcs):
            raise ValueError("incorrect native leaf extent or PC")
        chunks = [",".join(f"{pc:#x}u64" for pc in pcs[i:i+12]) for i in range(0, fee, 12)]
        lines += [f"        {fee}=>"] + [
            "            seq![" + chunk + ("]+" if i+1 < len(chunks) else "],")
            for i, chunk in enumerate(chunks)]
    lines += ["        _=>Seq::empty(),", "    }", "}",
              "pub proof fn extent(fee:nat) requires known(fee), ensures pcs(fee).len()==fee, {}",
              "}", ""]
    return "\n".join(lines)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("schedules", type=Path)
    cli.add_argument("--write", action="store_true")
    args = cli.parse_args()
    table = render(json.loads(args.schedules.read_text()))
    if args.write:
        TABLE.write_text(table)
    elif TABLE.read_text() != table:
        raise ValueError("different enrolled scalar libc PC table")
