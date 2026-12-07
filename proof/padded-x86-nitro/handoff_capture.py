"""Check the public offer and two flight samples used by the continuation gate."""
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def packet(data):
    return len(data).to_bytes(4, "big") + data


def check():
    replay = json.loads((HERE/"session-evidence.json").read_bytes())

    def archived(name):
        data = (HERE/"session"/name).read_bytes()
        if hashlib.sha256(data).hexdigest() != replay["archive_sha256"][name]:
            raise ValueError("different archive member " + name)
        return data

    wire = archived("public-frames.bin")
    policy = json.loads(archived("policy.json"))["manifest"]
    calls = json.loads(archived("socket-returns.json"))["calls"]
    pos = 0
    frames = []
    while pos < len(wire):
        n = int.from_bytes(wire[pos:pos+4],"big")
        end = pos+4+n
        if end > len(wire):
            raise ValueError("incomplete archived frame")
        frames.append(wire[pos:end])
        pos = end
    challenge, offer, first, second, request, _, _ = frames
    receipt = replay["approval"]["offer_receipt"]
    identity = [policy[k] for k in ("executable_sha256","model_sha256","tokenizer_sha256")]
    identity.append(replay["approval"]["configuration_sha256"])
    if (challenge != packet(bytes.fromhex(receipt["challenge"])) or
        hashlib.sha256(offer[4:]).hexdigest() != receipt["offer_sha256"]):
        raise ValueError("different accepted handshake")
    target = (b"ZTO1"+bytes.fromhex(receipt["responder_key"])+b"".join(map(bytes.fromhex,identity))+
              receipt["max_request_bytes"].to_bytes(4,"big")+receipt["max_response_bytes"].to_bytes(4,"big"))
    document = offer[4+176:]
    if not document or offer != packet(target+packet(document)):
        raise ValueError("different offer claim or document")
    def complete(sample, phase):
        return len(sample)==53 and sample[:5]==bytes((phase,0,0,0,48))

    # These are the full frame sends returned to the observer on the two
    # sides of the parent relay. The signed offer has already been replayed.
    sends=[(i,c) for i,c in enumerate(calls) if c[1]=="send"]
    expected=[("client_loopback",offer),("upstream_relay",first),("client_loopback",second),
              ("upstream_relay",request)]
    selected=sends[1:5]
    if len(selected)!=4:
        raise ValueError("missing handshake send")
    for (_,call),(role,frame) in zip(selected,expected):
        if call[:4]!=[role,"send",len(frame),len(frame)] or call[4]>call[5]:
            raise ValueError("different addressed return")
    if any(a[1][5]>b[1][4] for a,b in zip(selected,selected[1:])):
        raise ValueError("overlapping observer returns")
    rejected=0
    for phase,frame in [(2,first),(3,second)]:
        if not complete(bytes([phase])+frame,phase):
            raise ValueError("incomplete flight")
        for length in range(len(frame)):
            if complete(bytes([phase])+frame[:length],phase):
                raise ValueError("accepted short flight")
            rejected+=1
        if complete(bytes([5-phase])+frame,phase):
            raise ValueError("accepted crossed phase")
    return {"launch_id":replay["launch_id"],"document_bytes":len(document),
            "frame_sha256":[hashlib.sha256(v).hexdigest() for _,v in expected[:3]],
            "send_call_indices":[i for i,_ in selected],"strict_flight_prefixes_rejected":rejected,
            "second_forward_return_ns":selected[2][1][5],"request_forward_start_ns":selected[3][1][4]}


if __name__=="__main__":
    print(json.dumps(check(),indent=2,sort_keys=True))
