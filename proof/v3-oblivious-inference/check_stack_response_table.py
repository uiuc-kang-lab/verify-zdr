"""Check the public cut landmarks of the inline-buffer candidate."""
from hashlib import sha256
from pathlib import Path
from struct import pack

from check_worker_transport_table import ordinal_lines

TABLE=Path(__file__).with_name("stack_response_table.rs")


def render(rows):
    if len(rows)!=6484 or sha256(b"".join(pack("<Q",pc) for pc,_,_ in rows)).hexdigest()!=(
            "bd40903d6928dd760ac4e3a128325c28c20998e347dc9761ace74a369d7de860"):
        raise ValueError("different standard response-buffer schedule")
    visits,lines=ordinal_lines(rows,Path(__file__).name)
    cuts={0xa7cc30:1,0xa71633:66,0xa71899:131,0xa7189e:132,0xa7ccb3:6299,0xa7cce4:6413,0xa7ccf1:6484}
    if any(visits[pc]!=[n] for pc,n in cuts.items()):
        raise ValueError("different inline-buffer caller boundary")
    lines.extend(["        _=>Seq::empty(),","    }","}","pub proof fn boundaries()",
                  "    ensures "+", ".join(f"sites(0x{pc:x})==seq![{n}int]" for pc,n in cuts.items())+",",
                  "{}","}",""])
    return "\n".join(lines)


def validate(rows):
    if render(rows)!=TABLE.read_text():
        raise ValueError("different response-buffer visit table")
