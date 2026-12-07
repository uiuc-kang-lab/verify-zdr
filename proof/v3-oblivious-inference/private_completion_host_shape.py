"""Exercise two permitted receive schedules for the completion ingress's actual frame reader."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from private_completion_hardware import FIELDS,signed_action
import private_fixed_relay as fixed
from recipient_pair_host import frame


class Stream:
    def __init__(self,data,limit):
        self.data=data
        self.limit=limit
        self.used=0
        self.calls=0

    def recv(self,size):
        self.calls+=1
        result=self.data[self.used:self.used+min(size,self.limit)]
        self.used+=len(result)
        return result


def frame_reads(data,lo,hi):
    wire=len(data).to_bytes(4,"big")+data
    totals=[]
    for cap in (len(wire),1):
        stream=Stream(wire,cap)
        if frame(stream,lo,hi)!=data or stream.used!=len(wire):
            raise ValueError("different recovered public frame")
        totals.append(stream.calls)
    if totals!=[2,len(wire)]:
        raise ValueError("different outer frame reader")
    return totals


def validate_profile():
    """Match the formal widths and offer range to the selected launcher's actual field list."""
    widths=[]
    for i,(side,name,lo,hi) in enumerate(FIELDS):
        if side!=("caller" if i%2==0 else "guest"):
            raise ValueError("different submission direction")
        if name=="origin-offer" and i==1:
            offer=(lo,hi)
            widths.append("4+offer")
        elif lo==hi:
            widths.append(str(4+lo)+("nat" if i==0 else ""))
        else:
            raise ValueError("unexpected variable submission width")
    if len(FIELDS)!=7 or [FIELDS[i][1] for i in (1,4,5)]!=["origin-offer","request","response"]:
        raise ValueError("different submission layout")
    proof=Path(__file__).with_name("private_fixed_relay.rs").read_text()
    decl="pub open spec fn widths(offer:nat)->Seq<nat> {seq!["+",".join(widths)+"]}"
    if decl not in proof or f"requires {offer[0]}<=offer<={offer[1]}," not in proof:
        raise ValueError("launcher widths differ from the formal profile")


def shape(path,expected,profile=None,*,byte_cuts=False):
    validate_profile()
    if profile not in (None,fixed.PROFILE,fixed.NATIVE_PROFILE):
        raise ValueError("unrecognized ingress relay")
    wire=sha256()
    rows=[]
    for side,name,lo,hi in FIELDS:
        data=(path/f"{name}.bin").read_bytes()
        if not lo<=len(data)<=hi:
            raise ValueError("wire body outside protocol bounds")
        wire.update(len(data).to_bytes(4,"big"))
        wire.update(data)
        width=len(data)+4
        row=dict(side=side,flight=name,wire_bytes=width)
        if profile!=fixed.NATIVE_PROFILE:
            bounds=frame_reads(data,lo,hi)
            row["successful_python_recv"]=[width,width] if profile else bounds
        rows.append(row)
    if wire.hexdigest()!=expected:
        raise ValueError("frames differ from verified action")
    if profile==fixed.NATIVE_PROFILE:
        from native_serial_bytes import IMAGE,PIN
        if sha256(IMAGE.read_bytes()).hexdigest()!=PIN:
            raise ValueError("different native outer relay")
        wire_bytes=sum(r["wire_bytes"] for r in rows)
        invocations=3*len(rows)+2*int(byte_cuts)
        result=dict(flights=rows,successful_native_polls=2*wire_bytes,
                    successful_native_recv=wire_bytes,successful_native_send=wire_bytes,
                    successful_final_eof_recv=2,native_sha256=PIN,native_invocations=invocations,
                    helper_instructions=30*invocations+40*wire_bytes)
        if byte_cuts:
            # First four complete flights, then read the whole request and
            # write all but its final byte before the first split marker.
            req=rows[4]["wire_bytes"]
            before=sum(90+40*r["wire_bytes"] for r in rows[:4])+90+20*(2*req-1)
            result["helper_at_signed_receipt_given_order"]=[before+36,before+50+37]
        return result
    return dict(flights=rows,successful_framed_recv=[sum(r["successful_python_recv"][i] for r in rows) for i in (0,1)],
                successful_framed_sendall=(0 if profile else len(rows)),
                successful_single_byte_send=(sum(r["wire_bytes"] for r in rows) if profile else 0),
                successful_final_eof_recv=2)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    for name in ("run","offer","service","completion"):
        cli.add_argument(name,type=Path)
    cli.add_argument("--arm",choices=("admitted","refused"),required=True)
    args=cli.parse_args()
    verified=signed_action(args.run,args.arm,args.offer,args.service,args.completion)
    host=json.loads((args.run/"host.json").read_bytes())
    profile=host.get("ingress_relay")
    byte_cuts=host.get("receipt_sweeps")=="outer-request-response-bytes-v2"
    print(json.dumps(shape(args.run,verified["ingress_wire_sha256"],profile,byte_cuts=byte_cuts),indent=2))
