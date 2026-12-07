"""Exercise four independently enrolled sessions with out-of-order publications and polls."""
import json
from pathlib import Path
import importlib.util
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
PROOF=HERE.parent
spec=importlib.util.spec_from_file_location("private_fixture",PROOF/"padded-private-request/native.py")
fixture=importlib.util.module_from_spec(spec)
spec.loader.exec_module(fixture)


def replay(work):
    registry=PROOF/"padded-return-registry/registry.rs"
    exchange=HERE/"exchange.rs"
    combined=work/"registry.rs"
    combined.write_text(registry.read_text()+"\n"+exchange.read_text().replace("//!","//",1))
    submitted=PROOF/"padded-private-submission/submission.rs"
    rows=fixture.run(work,"exchange_peer",(HERE/"peer.rs").read_text(),[submitted,combined],[
        "socket=2 receipt=35 release=false","socket=0 receipt=36 release=true","socket=1 receipt=36 release=true"])
    files=[registry,exchange,submitted,HERE/"native.py",HERE/"peer.rs",HERE/"evidence.json",
           PROOF/"padded-private-request/native.py",PROOF/"padded-private-request/native-evidence.json",
           PROOF/"padded-private-return/native.py",PROOF/"padded-private-return/native-evidence.json"]
    return dict(rows=rows,inputs_sha256={str(f.relative_to(ROOT)):fixture.formal.parent.sha(f) for f in files})


if __name__=="__main__":
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(replay(Path(tmp)),sort_keys=True,indent=2))
