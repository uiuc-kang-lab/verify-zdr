"""Stage the enrolled Snow callback directly into the original selected-model vector."""
import argparse
import hashlib
import json
import os
import subprocess
from pathlib import Path
import sys
import tempfile
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "shared-responder-v2"))
import check_anonymous_application as original


def fixture():
    src = original.fixture()
    before = """                let mut plain=vec![0;ct.len()-16];
                assert_eq!(peer.read_message(ct,&mut plain).unwrap(),plain.len());"""
    after = """                let registered=crate::enrolled_callback::Enrolled{
                    owner:ADDR,local:ID,transport:peer,id:ID,cap:61440,padded:false};
                let (owner,own,plain)=registered.receive(&left.io.out,|owner,own,record|(owner,own,record.to_vec())).unwrap();
                assert_eq!((owner,own),(ADDR,ID));"""
    if src.count(before)!=1:
        raise ValueError("original selected-model callback site changed")
    return src.replace(before,after)+"\nmod enrolled_callback {\n"+(HERE/"snow.rs").read_text()+"\n}\n"


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--weights",type=Path)
    args=cli.parse_args()
    original_sha=hashlib.sha256(original.fixture().encode()).hexdigest()
    archived=json.loads((original.HERE/"anonymous-application-evidence.json").read_bytes())
    if original_sha!=archived["native_fixture_sha256"]:
        raise ValueError("original selected-model fixture differs from the historical native replay")
    src=fixture()
    with tempfile.TemporaryDirectory() as tmp:
        path=Path(tmp)/"fixture.rs"
        path.write_text(src)
        subprocess.run(["rustc","--edition","2021","-Zunpretty=ast-tree",path],check=True,stdout=subprocess.DEVNULL,
                       env=dict(os.environ,RUSTUP_TOOLCHAIN="1.100.0",RUSTC_BOOTSTRAP="1"))
    report={"original_native_fixture_sha256":original_sha,"staged_selected_native_sha256":hashlib.sha256(src.encode()).hexdigest(),
            "rustc_1_100_0_parsed":True,"inputs_sha256":{p.name:hashlib.sha256(p.read_bytes()).hexdigest()
            for p in [HERE/"selected.py",HERE/"snow.rs"]}}
    if args.weights:
        with tempfile.TemporaryDirectory() as tmp:
            work=Path(tmp)
            archive,entries=original.stage(work)
            original.previous.tools_and_checkpoint(work,args.weights.resolve(),archive)
            with patch.object(original,"fixture",lambda:src):
                report.update(original.native(work,entries,archive,args.weights.resolve()))
    print(json.dumps(report,sort_keys=True,indent=2))
