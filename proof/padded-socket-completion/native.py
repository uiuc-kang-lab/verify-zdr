"""Run addressed live loopback peers under deterministic partial I/O outcomes."""
import importlib.util
import json
from pathlib import Path
import tempfile
from unittest.mock import patch

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
PROOF=HERE.parent


def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    m=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


previous=load("socket_fixture",PROOF/"padded-socket-enrollment/native.py")
formal=load("full_route",HERE/"check.py")


def replay(work):
    fixture=previous.fixture
    registry=PROOF/"padded-return-registry/registry.rs"
    exchange=PROOF/"padded-enrolled-exchange/exchange.rs"
    combined=work/"registry.rs"
    combined.write_text(registry.read_text()+"\n"+exchange.read_text().replace("//!","//",1))
    add=fixture.formal.install
    def install(lib):
        article=add(lib)
        previous.formal.install(lib)
        formal.append(lib)
        return article
    old_peer=previous.HERE/"peer.rs"
    original=old_peer.read_text()
    connection=original[original.index("fn connection()"):original.index("fn main()")]
    once=previous.formal.service.once
    connection=once(connection,"fn connection()","fn connection(mode:Fault)")
    connection=once(connection,"Wire(server)","Wire::new(server,mode,false)")
    connection=once(connection,"Wire(client)","Wire::new(client,mode,true)")
    peer=once((HERE/"peer.rs").read_text(),"// QUALIFIED_TCP_CONNECTION",connection)
    submitted=PROOF/"padded-private-submission/submission.rs"
    rows=[
        "7 Honest response=61474 receipt=36 release=true confirmation=true",
        "1 ResponseWrite response=7 receipt=0 release=false confirmation=false",
        "4 ReceiptWrite response=61474 receipt=35 release=false confirmation=false",
        "0 Honest response=61474 receipt=36 release=true confirmation=true",
        "2 ResponseFlush response=61474 receipt=0 release=false confirmation=false",
        "5 ReceiptFlush response=61474 receipt=36 release=false confirmation=true",
        "3 ResponseRead response=61474 receipt=0 release=false confirmation=false",
        "6 ServiceRead response=61474 receipt=35 release=true confirmation=false",
    ]
    with patch.object(fixture.formal,"install",install):
        got=fixture.run(work,"socket_completion",peer,[submitted,combined],rows)
    files=[HERE/"native.py",HERE/"peer.rs",HERE/"evidence.json",HERE/"completion.rs",HERE/"check.py",old_peer,
           previous.HERE/"native.py",previous.HERE/"native-evidence.json",registry,exchange,submitted]
    return dict(rows=got,inputs_sha256={str(p.relative_to(ROOT)):formal.sha(p) for p in files})


if __name__=="__main__":
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(replay(Path(tmp)),sort_keys=True,indent=2))
