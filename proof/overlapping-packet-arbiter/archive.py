"""Decode the archived public release/second-flight span and render immutable host vectors."""
import json
import sys

from build import pinned

PARENT="proof/ideal-attestation/stopped_public_observer_evidence.json"
PIN="e3e55dc2334d1d19c48a359fb15b441971eddbf79e3e445ef7f4ba6ddd070929"
PINS={
    "proof/model-decoder/interleaved_peers_evidence.json":"bd3bcfa58498555e42142486cb7e2497e43fd9e7c13046f4009e5b6bfaeccbe6",
    "proof/noise-packets/native_relay_evidence.json":"be4e9d2a698f3084796270c470656878c90af20efe621507c6754c73caf74eee",
}


def array(b):
    return "["+",".join(map(str,b))+"]"


def render(root, destination):
    pinned(root/PARENT,PIN)
    source=json.loads((root/PARENT).read_bytes())
    for name,pin in PINS.items():
        pinned(root/name,pin)
    for name,pin in source["inputs_sha256"].items():
        pinned(root/name,pin)
    sys.path.insert(0,str(root/"proof/ideal-attestation"))
    import native_relay_stopping as relay
    tokens=relay.archived("honest","max")
    if tokens!=relay.archived("honest","cortex-a53"):
        raise ValueError("different public traces for the two CPU fixtures")
    lanes=["original","framed"]
    first={}
    second={}
    received=[bytearray(),bytearray()]
    groups=[]
    observations=[]
    for i,event in enumerate(tokens):
        phase=event["phase"]
        if phase not in ("first","second"):
            continue
        value=bytes.fromhex(event["bytes"])
        if event["kind"]=="read":
            lane,role=event["source"].split("/")
            owner=lanes.index(lane)
            if role!=("client" if phase=="first" else "service") or len(value)!=52 or value[:4]!=b"\0\0\0\x30":
                raise ValueError("different first/second frame shape")
            frames=first if phase=="first" else second
            if owner in frames:
                raise ValueError("duplicate source flight")
            frames[owner]=value
            if phase=="second":
                if len(received[owner])!=52:
                    raise ValueError("absent full first-flight release")
                observations.append([i,"read_second",owner])
        elif phase=="first":
            lane,role=event["destination"].split("/")
            owner=lanes.index(lane)
            if role!="service" or owner not in first or len(received[owner])==52:
                raise ValueError("invalid release location")
            received[owner].extend(value)
            if not first[owner].startswith(received[owner]):
                raise ValueError("mismatched retained first-flight bytes")
            done=len(received[owner])==52
            groups.append((owner,value,done))
            if done:
                observations.append([i,"last_first_write",owner])
    expected=[[19,"last_first_write",1],[37,"last_first_write",0],[38,"read_second",0],[39,"read_second",1]]
    if observations!=expected or set(first)!={0,1} or set(second)!={0,1}:
        raise ValueError("changed overlapping public observation interval")
    text="const FIRST:[[u8;52];2]=["+array(first[0])+","+array(first[1])+"];\n"
    text+="const SECOND:[[u8;52];2]=["+array(second[0])+","+array(second[1])+"];\n"
    text+="const GROUPS:&[(usize,&[u8],bool)]=&[\n"
    for lane,b,done in groups:
        text+=f"({lane},&{array(b)},{str(done).lower()}),\n"
    destination.write_text(text+"];\n")
    return {"fixtures":["max/honest","cortex-a53/honest"],"public_span_events":observations,
            "first_sendall_groups":len(groups),"first_wire_bytes_per_service":[len(s) for s in received]}
