"""Count private-origin slot consumption and the successful parent wipe inside one exchange."""
import argparse
import json
from hashlib import sha256
from pathlib import Path

from check_private_recipient_slots import Image,ORIGIN,BRANCH,machine,private_slots,STATE,SLOTS,replay
from check_child_start import native_row
from check_recipient_completion_order import Routine,require
from check_worker_transport_table import ordinal_lines

TABLE=Path(__file__).with_name("private_origin_pcs.rs")
WIPE=0x1adde8
WIPED=0x1ade1e


def scrub(image):
    m=machine(image,WIPE,WIPED)
    private_slots(m)
    m.setreg("rsp",STATE-0x320)
    pc=WIPE
    rows=[]
    while pc!=WIPED:
        require(WIPE<=pc<WIPED and len(rows)<7169,"unexpected private-origin wipe")
        row=native_row(m,image.load(pc,15,5),pc,[],[(STATE,STATE+SLOTS)])
        if row[2]:
            logical=len(rows)-1
            require(row[2]==[(STATE+5*(logical//8)+logical%8,1)],"different private-origin wipe store")
        rows.append(row)
        pc=m.get("rip")
    require(len(rows)==7169 and m.get("rax")==4480,"incomplete private-origin wipe")
    require(all(m.fixed(m.mem(STATE+i))==0 for i in range(SLOTS)),"private bytes survived successful wipe")
    return rows


def render(callback,wipe):
    out=["//! Generated from the enrolled private-origin recipient callback and parent wipe.",
         "use vstd::prelude::*;","verus! {"]
    for name,rows in (("callback",callback),("wipe",wipe)):
        visits,_=ordinal_lines(rows,Path(__file__).name)
        out+=["pub closed spec fn "+name+"(pc:u64)->Seq<int> {","    match pc {"]
        for pc,positions in sorted(visits.items()):
            step=positions[1]-positions[0] if len(positions)>1 else 0
            if len(positions)>8 and positions==list(range(positions[0],positions[-1]+1,step)):
                expr=f"Seq::new({len(positions)},|i:int|{positions[0]}+i*{step})"
            elif len(positions)>=32 and len(positions)%4==0:
                width=len(positions)//4
                group=positions[width]-positions[0]
                require(positions==[positions[0]+(i//width)*group+(i%width)*step for i in range(len(positions))],
                        "different four-slot validator visits")
                expr=f"Seq::new({len(positions)},|i:int|{positions[0]}+(i/{width})*{group}+(i%{width})*{step})"
            else:
                expr="seq!["+ ",".join(map(str,positions))+"]"
            out.append(f"        0x{pc:x}=>{expr},")
        out+=["        _=>Seq::empty()","    }","}"]
    require(callback[-1][0]==0x1aad69 and callback[27763][0]==BRANCH and len(callback)==27784 and
            wipe[-1][0]==0x1ade1c and len(wipe)==7169,"different private-origin retirement cuts")
    out+=["pub proof fn boundaries()","    ensures callback(0x1aad69)==seq![27784int],",
          "        callback(0x1b44de)==seq![27764int],","        wipe(0x1adde8)==seq![1int],",
          "        wipe(0x1ade1c)==Seq::new(896,|i:int|9+i*8),","{}","}",""]
    return "\n".join(out)


def check(path,callback=None):
    image=Image(path)
    identity=json.loads(Path(__file__).with_name("private-ingress-fixture").joinpath("guest-image.json").read_bytes())
    component=identity["components"][identity["entry"]]
    require(identity["entry"]=="/usr/bin/v3-recipient-origin" and component["bytes"]==len(image.data) and
            sha256(image.data).hexdigest()==component["sha256"]==ORIGIN,"different private-ingress origin")
    body=Routine(path,0x1ad910,image.sizes[0x1ad910])
    for pc,target in [(0x1add00,0x1a6690),(0x1add96,0x1a8500),(0x1ade49,0x1ad240)]:
        require(body.code[pc][0]=="call" and int(body.code[pc][1].split()[0],16)==target,"different delivery call")
    # Check the complete success branch through acquire, send, wipe, then the recipient child's wait.
    for pc in (0x1add00,0x1add1c,0x1add96,WIPE,WIPED):
        require(body.reaches(body.entry,0x1ade49) and not body.reaches(body.entry,0x1ade49,pc),
                "recipient wait bypasses successful delivery stage")
    require(body.code[0x1add9b]==("test","%rax,%rax") and body.edges[0x1add9e]=={WIPE,0x1adda0}
            and not body.reaches(0x1adda0,0x1ade49),"failed private send reaches recipient wait")
    require(body.code[0x1add9e][0]=="je" and int(body.code[0x1add9e][1].split()[0],16)==WIPE,
            "different successful wipe edge")
    if callback is None:
        _,callback=replay(image)
    wipe=scrub(image)
    require(TABLE.read_text()==render(callback,wipe),"different private-origin ordinal table")
    from check_recipient_slot_count import substitute
    changed=substitute(image,0x1addf2,bytes.fromhex("c684042103000000"),bytes.fromhex("c684042003000000"))
    try:
        scrub(changed)
    except ValueError as error:
        require(str(error)=="different private-origin wipe store","unexpected changed wipe result")
    else:
        raise ValueError("wrong compiled wipe accepted")
    return len(callback)+len(wipe)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("origin",type=Path)
    print(check(parser.parse_args().origin))
