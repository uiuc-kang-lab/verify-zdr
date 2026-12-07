"""Run three genuine loopback TCP handshakes using the local fixture signer."""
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


fixture=load("private_harness",PROOF/"padded-private-request/native.py")
formal=load("socket_proof",HERE/"check.py")


def replay(work):
    registry=PROOF/"padded-return-registry/registry.rs"
    exchange=PROOF/"padded-enrolled-exchange/exchange.rs"
    combined=work/"registry.rs"
    combined.write_text(registry.read_text()+"\n"+exchange.read_text().replace("//!","//",1))
    add=fixture.formal.install
    def install(lib):
        article=add(lib)
        formal.install(lib)
        return article
    submitted=PROOF/"padded-private-submission/submission.rs"
    with patch.object(fixture.formal,"install",install):
        rows=fixture.run(work,"owned_tcp_peers",(HERE/"peer.rs").read_text(),[submitted,combined],[
            "crossed same policy and challenge: 2 refused, 0 seats allocated",
            "honest socket=0 channel request=16425 exact, second transfer refused"])
    files=[HERE/"native.py",HERE/"peer.rs",HERE/"evidence.json",HERE/"socket.rs",HERE/"projections.rs",
           HERE/"check.py",registry,exchange,submitted,PROOF/"padded-private-request/native.py",
           PROOF/"padded-private-request/native-evidence.json",PROOF/"padded-private-return/native.py"]
    return dict(rows=rows,inputs_sha256={str(p.relative_to(ROOT)):formal.sha(p) for p in files})


if __name__=="__main__":
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(replay(Path(tmp)),sort_keys=True,indent=2))
