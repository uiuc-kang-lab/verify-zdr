"""Stage the fixed-cap service from the same source overlays as the ARM64 build."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy

HERE=Path(__file__).resolve().parent
ARM=HERE.parent/"padded-arm64"


def stage(directory):
    directory.mkdir()
    arm=runpy.run_path(str(ARM/"build.py"))
    service=arm["replay"].stage(directory)/"nitro/src/protocol.rs"
    source=service.read_text()
    for name,body in [("request(","request.in"),("serve_model<","service.in")]:
        source=arm["install_body"](source,name,(ARM/body).read_text())
    service.write_text(source)
    pin=hashlib.sha256(service.read_bytes()).hexdigest()
    if pin!=json.loads((ARM/"evidence.json").read_bytes())["staged_protocol_sha256"]:
        raise ValueError("padded protocol identity differs")
    return pin


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory",type=Path)
    print(stage(parser.parse_args().directory))
