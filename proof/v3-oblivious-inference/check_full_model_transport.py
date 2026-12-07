"""Join an enrolled model computation, service response and original client delivery."""
import argparse
import json
from hashlib import sha256
from pathlib import Path
from struct import pack

from check_peer_publication_cutoff import (Image,Cutoff,Peer,Provider,OPEN_FIELDS,execute,extract,enrolled_elf,require)
from check_service_model_body import evaluate,sample


def check(client,kernel,service,model,admitted):
    image=Image(client)
    vdso=extract(enrolled_elf(kernel))
    provider=Provider(image)
    computed={}
    reference=None
    for eligible in (True,False):
        def select(base,payload):
            # The other clock outcome uses the same request, model and cancellation input.
            if not computed:
                accepted,body=evaluate(base,model,payload)
                require(accepted==admitted,"different enrolled service request decision")
                computed[payload]=body
            require(payload in computed,"different authenticated model input")
            body=computed[payload]
            expected=bytes.fromhex("563341310000000200000011000001e8") if admitted else b"V3A1"+bytes(12)
            require(body==expected,"different enrolled fixture model response")
            selected,rows=sample(base,body,eligible)
            require(len(rows)==100,"different service publication and selection count")
            return selected

        peer=Peer(provider,service,admitted,False,select)
        worker=Cutoff(vdso,admitted,True,peer=peer,valid=True)
        worker.expected_bit=int(admitted and eligible)
        material=peer.send_key+peer.receive_key
        fields=OPEN_FIELDS+tuple((i,8,int.from_bytes(material[i:i+8],"little")) for i in range(0,64,8))
        _,_,(bit,stages)=execute(image,vdso,0,False,continuation=worker,session_fields=fields)
        rows,cleanup,published=worker.delivery
        require(len(computed)==1 and peer.record[10:]==(next(iter(computed.values())) if eligible else bytes(16)),
                "different selected model reply")
        digest=sha256(b"".join(pack("<Q",pc) for pc,_,_ in rows)).hexdigest()
        require((len(rows),digest)==(8169,"333192223a1ebd703115590b8e56471978ee366d63f143e1c4f8cf831f0aa53b"),
                "different computed reply delivery schedule")
        require(bit==int(admitted and eligible),"different model publication readiness")
        require((len(cleanup),len(published))==(6935,253),"different model publication length")
        require([len(stage) for stage in stages]==[34,2438,894,392,3496,317,833,204],
                "different coordinator or notification continuation")
        full=(rows,cleanup,published,*stages)
        schedule=sha256(json.dumps(full,separators=(",",":")).encode()).hexdigest()
        require(schedule=="0cfb489ddbf32ffc94384a4eda67b7365d1152b7ad3614c4e4ecae937147020e",
                "changed client instruction or memory-address trace")
        if reference is not None:
            require(full==reference,"service eligibility changed client PCs or addresses")
        reference=full
        print("admitted" if admitted else "refused","ready" if eligible else "miss",peer.record[10:].hex(),len(rows),len(cleanup),len(published),sum(map(len,stages)),bit,
              flush=True)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    for name in ("client","kernel","service","model"):
        cli.add_argument(name,type=Path)
    cli.add_argument("arm",choices=("admitted","refused"))
    a=cli.parse_args()
    check(a.client,a.kernel,a.service,a.model,a.arm=="admitted")
