"""Generate proof ordinals for the two physical worker response authentication paths."""
from hashlib import sha256
from pathlib import Path
from struct import pack

from check_worker_transport_table import ordinal_lines

TABLE=Path(__file__).with_name("worker_open_table.rs")
PINS={
    "authentic":(8169,"333192223a1ebd703115590b8e56471978ee366d63f143e1c4f8cf831f0aa53b",[7557]),
    "rejected":(6431,"edf53cd1444e751996199575b750c33e679753dd517aa0d7da4110f637ebbfea",[]),
}


def render(paths):
    output=[]
    for name,(count,digest,sends) in PINS.items():
        rows=paths[name]
        if len(rows)!=count or sha256(b"".join(pack("<Q",pc) for pc,_,_ in rows)).hexdigest()!=digest:
            raise ValueError("different response authentication schedule")
        visits,lines=ordinal_lines(rows,Path(__file__).name)
        if visits[0xa80808]!=[count] or visits.get(0xdb8e8c,[])!=sends:
            raise ValueError("different response receipt or return ordinal")
        if not output:
            output+=lines[:3]
        output+=[lines[3].replace("sites(",name+"(")]+lines[4:]+["        _=>Seq::empty(),","    }","}"]
    output+=["pub open spec fn sites(valid:bool,pc:u64)->Seq<int> {",
             "    if valid { authentic(pc) } else { rejected(pc) }","}",
             "pub proof fn boundaries(valid:bool)",
             "    ensures sites(valid,0xa80808)==seq![if valid {8169int} else {6431int}],",
             "        sites(valid,0xdb8e8c)==if valid {seq![7557int]} else {Seq::<int>::empty()},",
             "{}","}",""]
    return "\n".join(output)


def validate(paths):
    if TABLE.read_text()!=render(paths):
        raise ValueError("different worker authentication proof table")
