"""Run the pooled transfer on local TCP with independently controlled return values."""
import importlib.util
import json
from pathlib import Path
import tempfile
import subprocess
from types import SimpleNamespace
from unittest.mock import patch

HERE=Path(__file__).resolve().parent
PROOF=HERE.parent
ROOT=PROOF.parent
spec=importlib.util.spec_from_file_location("completion_fixture",PROOF/"padded-socket-completion/native.py")
parent=importlib.util.module_from_spec(spec)
spec.loader.exec_module(parent)


def check(work):
    fixture=parent.previous.fixture
    add=fixture.formal.install
    def install(lib):
        article=add(lib)
        parent.previous.formal.install(lib)
        parent.formal.append(lib)
        return article
    registry=PROOF/"padded-return-registry/registry.rs"
    exchange=PROOF/"padded-enrolled-exchange/exchange.rs"
    combined=work/"registry.rs"
    combined.write_text(registry.read_text()+"\n"+exchange.read_text().replace("//!","//",1))
    old=parent.previous.HERE/"peer.rs"
    code=old.read_text()
    connect=code[code.index("fn connection()"):code.index("fn main()")]
    once=parent.formal.once
    for before,after in [("fn connection()","fn connection(mode:Mode,stats:Arc<Mutex<Labels>>)"),
        ("let service=std::thread::spawn","let server_stats=stats.clone();let service=std::thread::spawn"),
        ("Wire(server)","Wire::new(server,false,mode,server_stats)"),("Wire(client)","Wire::new(client,true,mode,stats)")]:
        connect=once(connect,before,after)
    if connect.count("Duration::from_secs(15)")!=2:raise ValueError("changed socket timeouts")
    connect=connect.replace("Duration::from_secs(15)","Duration::from_secs(120)")
    peer=once((HERE/"peer.rs").read_text(),"// QUALIFIED_TCP_CONNECTION",connect)
    submitted=PROOF/"padded-private-submission/submission.rs"
    expected={0:"write(0,false)",1:"write(3,false)",2:"write(16425,false)",3:"write(16425,true) flush(false)",
              4:"write(16425,true) flush(true) read(0,false)",5:"write(16425,true) flush(true) read(11,false)",
              6:"write(16425,true) flush(true) read(16424,false)",7:"write(16425,true) flush(true) read(16425,true)"}
    rows=[f"socket={i} {expected[i]} calls={int(i==7)} release={str(i==7).lower()}" for i in [1,7,3,0,6,2,5,4]]
    def invoke(command, **kwargs):
        if len(command)==1 and Path(command[0]).name=="pool_request_stops":
            kwargs["timeout"]=600
        return subprocess.check_output(command,**kwargs)
    with patch.object(fixture.formal,"install",install), patch.object(
        fixture.fixture,"subprocess",SimpleNamespace(check_output=invoke)
    ):
        got=fixture.run(work,"pool_request_stops",peer,[submitted,combined],rows)
    files=[HERE/"peer.rs",HERE/"native.py",HERE/"evidence.json",old,parent.HERE/"native.py",
           parent.HERE/"native-evidence.json",registry,exchange,submitted]
    return dict(rows=got,inputs_sha256={str(p.relative_to(ROOT)):parent.formal.sha(p) for p in files})


if __name__=="__main__":
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(tmp)),sort_keys=True,indent=2))
