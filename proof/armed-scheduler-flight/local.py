"""Exercise the joined scheduler, its installed transport, and actual addressed game calls."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib

import check_join as qual

HERE=qual.HERE
ROOT=HERE.parents[1]
PARENT=HERE.parent/"approved-issuer-transport/local.rs"
PARENT_SHA="2bc108c506a36adbea3dfa4260b029ac73664b86ed3bfc9b0fa5b47ea3a0050e"
EXPECTED="rejected=1 connected=1 delivered=1 request_cipher_bytes=30 response_cipher_bytes=32 receipt_digest_bytes=32"


def run(work,graph,weights):
    src=work/"article";src.mkdir()
    entry,_=qual.stage(src,graph)
    ex=graph/"applications/exports"
    layout=json.loads((HERE/"native-layout.json").read_bytes())
    roots={}
    trees=qual.old.graph.parent.handoff.identity
    checked=json.loads((HERE.parent/"approved-issuer-transport/graph-evidence.json").read_bytes())["source_trees_sha256"]
    for name,item in layout.items():
        rel=item["source"]
        source=(ROOT/rel.removeprefix("repo/")) if rel.startswith("repo/") else (graph/"applications"/rel)
        roots[name]=(source,item["deps"])
    if trees.tree_manifest(roots,checked)!=checked:
        raise ValueError("different runtime custody sources")
    for name,(path,deps) in roots.items():
        directory=work/name
        directory.mkdir()
        source=entry if name=="approved_first" else path
        manifest=(f'[package]\nname="{name}"\nversion="0.1.0"\nedition="2021"\n'
                  f'[lib]\npath={json.dumps(str(source))}\n[dependencies]\n'
                  f'vstd={{path={json.dumps(str(ROOT/".tools/verus-source/source/vstd"))}}}\n')
        manifest += "".join(f'{dep}={{path="../{dep}"}}\n' for dep in deps)
        (directory/"Cargo.toml").write_text(manifest+layout[name].get("features",""))
    if qual.sha(PARENT)!=PARENT_SHA:
        raise ValueError("different native issuer and client")
    code=PARENT.read_text().split("fn main() {")[0].replace("client, exchange, handshake, issued::Issued,","client,")
    (work/"main.rs").write_text(code+(HERE/"local.rs.in").read_text())
    for n in ("noise.rs","memory.rs"):
        shutil.copyfile(ROOT/"tee/src"/n,work/n)
    snow=ROOT/"tee/vendor/snow"
    (work/"Cargo.toml").write_text(f'''[package]
name="armed-scheduler-native"
version="0.1.0"
edition="2021"
[[bin]]
name="armed-scheduler-native"
path="main.rs"
[dependencies]
approved_first={{path="approved_first"}}
confined_boundary={{path="confined_boundary"}}
public_external={{path="public_external"}}
run_custody={{path="run_custody"}}
zeroize="=1.8.2"
snow={{path={json.dumps(str(snow))},default-features=false,features=["default-resolver","use-getrandom","use-chacha20poly1305","use-curve25519","use-sha2"]}}
''')
    shutil.copyfile(ROOT/"tee/Cargo.lock",work/"Cargo.lock")
    subprocess.run(["cargo","metadata","--offline","--format-version=1"],cwd=work,stdout=subprocess.DEVNULL,check=True)
    def registry(lock):
        return {(p['name'],p['version'],p['source'],p['checksum']) for p in tomllib.loads(lock.read_text())['package'] if 'source' in p}
    deps=registry(work/"Cargo.lock")
    if not deps or not deps<=registry(ROOT/"tee/Cargo.lock"):
        raise ValueError("different selected Snow dependencies")
    build=subprocess.check_output(["cargo","build","--offline","--locked","--release","--quiet","--message-format=json-render-diagnostics"],cwd=work,text=True)
    binary,=[r["executable"] for line in build.splitlines() if (r:=json.loads(line)).get("executable")]
    line=subprocess.check_output([binary,weights],text=True).strip()
    if line!=EXPECTED:
        raise ValueError("different scheduler handoff replay: "+line)
    files=[HERE/"local.rs.in",HERE/"local.py",HERE/"native-layout.json",ROOT/"tee/src/noise.rs",ROOT/"tee/src/memory.rs",ROOT/"tee/Cargo.lock"]
    return {"execution":line,"source_sha256":{str(f.relative_to(ROOT)):qual.sha(f) for f in files},
            "registry_sha256":qual.sha(work/"Cargo.lock"),"native_issuer_fixture_sha256":PARENT_SHA,
            "scheduler_source_sha256":qual.sha(entry),"joint_sources_sha256":{n:qual.sha(src/n) for n in qual.FILES},
            "issuer_custody_graph_sha256":qual.GRAPH,"checked_model_sha256":"a74093f6d736652f709bbfd39c436c32601125d56c674215a4b67153cf1805e9"}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--graph-work",type=Path,required=True)
    p.add_argument("--weights",type=Path,default=ROOT/".tools/qwen3/weights.bf16")
    args=p.parse_args()
    with tempfile.TemporaryDirectory() as t:
        print(json.dumps(run(Path(t),args.graph_work.resolve(),args.weights.resolve()),sort_keys=True,indent=2))
