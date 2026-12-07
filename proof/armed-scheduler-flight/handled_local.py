"""Run the selected Qwen handler on the live issuer/scheduler transport and check the receipt."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib

import check_handler as handler
import runpy
from types import SimpleNamespace

HERE=Path(__file__).resolve().parent
prior=SimpleNamespace(**runpy.run_path(str(HERE/"local.py")))
ROOT=prior.ROOT
EXPECTED="malformed_invocations=0 selected=Qwen3 prompt=hello tokens=2 opened=Hello! request_cipher_bytes=38 response_cipher_bytes=32 matched_receipt=true"


def run(work,graph,weights):
    src=work/"article"
    src.mkdir()
    entry,_=handler.stage(src,graph)
    layout=json.loads((HERE/"native-layout.json").read_bytes())
    roots={}
    for n,item in layout.items():
        rel=item["source"]
        source=(ROOT/rel.removeprefix("repo/")) if rel.startswith("repo/") else (graph/"applications"/rel)
        roots[n]=(source,item["deps"])
    checked=json.loads((HERE.parent/"approved-issuer-transport/graph-evidence.json").read_bytes())["source_trees_sha256"]
    if handler.joined.old.graph.parent.handoff.identity.tree_manifest(roots,checked)!=checked:
        raise ValueError("different runtime closure")
    for n,(source,deps) in roots.items():
        directory=work/n
        directory.mkdir()
        source=entry if n=="approved_first" else source
        manifest=(f'[package]\nname="{n}"\nversion="0.1.0"\nedition="2021"\n'
                  f'[lib]\npath={json.dumps(str(source))}\n[dependencies]\n'
                  f'vstd={{path={json.dumps(str(ROOT/".tools/verus-source/source/vstd"))}}}\n')
        manifest+="".join(f'{d}={{path="../{d}"}}\n' for d in deps)
        (directory/"Cargo.toml").write_text(manifest+layout[n].get("features",""))
    if handler.sha(prior.PARENT)!=prior.PARENT_SHA:
        raise ValueError("different native issuer and attestation fixture")
    base=prior.PARENT.read_text().split("fn main() {")[0].replace("client, exchange, handshake, issued::Issued,","client,")
    (work/"main.rs").write_text(base+(HERE/"handled_local.rs.in").read_text())
    for f in ("noise.rs","memory.rs"):
        shutil.copyfile(ROOT/"tee/src"/f,work/f)
    deps=["approved_first","confined_boundary","confined_inference","public_external","run_custody"]
    (work/"Cargo.toml").write_text('[package]\nname="handled-scheduler-native"\nversion="0.1.0"\nedition="2021"\n'
        '[[bin]]\nname="handled-scheduler-native"\npath="main.rs"\n[dependencies]\n'
        +''.join(f'{d}={{path="{d}"}}\n' for d in deps)+'zeroize="=1.8.2"\n'
        +f'snow={{path={json.dumps(str(ROOT/"tee/vendor/snow"))},default-features=false,features=["default-resolver","use-getrandom","use-chacha20poly1305","use-curve25519","use-sha2"]}}\n')
    shutil.copyfile(ROOT/"tee/Cargo.lock",work/"Cargo.lock")
    subprocess.run(["cargo","metadata","--offline","--format-version=1"],cwd=work,check=True,stdout=subprocess.DEVNULL)
    def registry(lock):
        return {(p['name'],p['version'],p['source'],p['checksum']) for p in tomllib.loads(lock.read_text())['package'] if 'source' in p}
    deps=registry(work/"Cargo.lock")
    if not deps or not deps<=registry(ROOT/"tee/Cargo.lock"):
        raise ValueError("different selected Snow dependencies")
    build=subprocess.check_output(["cargo","build","--offline","--locked","--release","--quiet","--message-format=json-render-diagnostics"],cwd=work,text=True)
    binary,=[r["executable"] for line in build.splitlines() if (r:=json.loads(line)).get("executable")]
    line=subprocess.check_output([binary,weights],text=True).strip()
    if line!=EXPECTED:
        raise ValueError("different checked application run: "+line)
    inputs=[HERE/"handled_local.rs.in",Path(__file__),HERE/"local.py",HERE/"native-layout.json",ROOT/"tee/src/noise.rs",ROOT/"tee/src/memory.rs",ROOT/"tee/Cargo.lock"]
    return {"execution":line,"proof_sha256":handler.sha(HERE/"handler-evidence.json"),
            "source_sha256":{str(f.relative_to(ROOT)):handler.sha(f) for f in inputs},
            "staged_sha256":{f.name:handler.sha(f) for f in src.glob("*.rs*")},"registry_sha256":handler.sha(work/"Cargo.lock"),
            "checked_model_sha256":"a74093f6d736652f709bbfd39c436c32601125d56c674215a4b67153cf1805e9","native_issuer_fixture_sha256":prior.PARENT_SHA}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--graph-work",type=Path,required=True)
    p.add_argument("--weights",type=Path,default=ROOT/".tools/qwen3/weights.bf16")
    a=p.parse_args()
    with tempfile.TemporaryDirectory() as t:
        print(json.dumps(run(Path(t),a.graph_work.resolve(),a.weights.resolve()),sort_keys=True,indent=2))
