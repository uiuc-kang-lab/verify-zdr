"""Compare actual selected guest totals, new host receives and withheld receipt frames."""
import hashlib
import json
from pathlib import Path
import subprocess

def run(args):
    p=subprocess.run(args,text=True,capture_output=True,timeout=60)
    assert p.returncode==0,p.stderr
    return p.stdout.strip().splitlines()

def check(root,exe,archive):
    assert run([exe,"errors"])==["ok"]
    profiles={}
    for cpu,cases in archive["profiles"].items():
        profiles[cpu]={}
        for name,case in cases.items():
            rows=archive["traces"][case["trace_sha256"]]
            data=[bytearray(),bytearray()]; frames=[[],[]];receipts=[bytearray(),bytearray()]
            hs=[0,0]
            for i,kind,wire,_ in rows:
                buf=bytes.fromhex(wire)
                if kind=="read" and len(frames[i])<2:
                    assert len(buf)==[52,30][len(frames[i])]
                    frames[i].append(buf)
                elif kind=="write" and len(frames[i])==1:
                    assert hs[i]==0 and len(buf)==52
                    hs[i]=len(buf)
                elif kind=="write" and len(frames[i])==2:
                    data[i].extend(buf)
                elif kind=="read":
                    receipts[i].extend(buf)
            lines=run([exe,data[0].hex(),data[1].hex()])
            assert len(lines)==3
            totals=[];bodies=[];hashes=hashed=0;tails=[]
            for i,line in enumerate(lines[:2]):
                owner,n,published,queued,steps=line.split(" ")
                assert int(owner)==i and int(n)==len(data[i])
                assert sum(map(int,steps.split(",")))==int(n)
                assert case["guest_sent_received"][i][1]==hs[i]+int(n)
                assert bytes.fromhex(published)==receipts[i]
                assert int.from_bytes(data[i][:4],"big")==32
                if receipts[i]:
                    assert len(receipts[i])==36 and bytes.fromhex(published)[4:]==hashlib.sha256(data[i][4:]).digest()
                    assert len(data[i])==36 and bytes.fromhex(queued)==bytes(range(0x71,0x76))
                    hashes+=1;hashed+=len(data[i])-4
                else:
                    assert len(data[i])==35 and steps.endswith(",0") and not queued
                totals.append(int(n));bodies.append(len(data[i])-4);tails.append(len(bytes.fromhex(queued)))
            assert lines[2]==f"hash {hashes} {hashed}"
            profiles[cpu][name]={"trace_sha256":case["trace_sha256"],"native_guest_recv_totals":[entry[1] for entry in case["guest_sent_received"]],
                "handshake_recv_bytes":hs,"received_since_enrollment":totals,"headers":8,"response_body_bytes":sum(bodies),
                "hash_calls":hashes,"hash_input_bytes":hashed,"standard_sha256_blocks":hashes,"fresh_trailing_bytes_unconsumed":tails}
    tight={}
    for n in (26,56):
        body=bytes(range(n));frame=n.to_bytes(4,"big")+body
        lines=run([exe,frame.hex(),frame.hex()])
        assert lines[2]==f"hash 2 {2*n}"
        for i,line in enumerate(lines[:2]):
            owner,r,receipt,tail,steps=line.split(" ")
            assert int(owner)==i and int(r)==sum(map(int,steps.split(",")))==n+4
            assert bytes.fromhex(receipt)==bytes([0,0,0,32])+hashlib.sha256(body).digest()
            assert bytes.fromhex(tail)==bytes(range(0x71,0x76))
        blocks=(n+72)//64
        assert 30*blocks==n+4 and (n!=26 or 5*36==6*(n+4))
        tight[str(n)]={"R_per_connection":n+4,"sha256_blocks_per_digest":blocks,"published_per_connection":36}
    return {"tight_frame_costs":tight,"profiles":profiles,"error_checks":["interrupt_then_short_header_then_failure","duplicate_address_no_read","malformed_header_preserves_tail",
             "explicit_stop_leaves_all_input","foreign_slot_and_empty_buffer_no_read"]}
