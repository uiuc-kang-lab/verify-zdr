"""Exercise two independent private CLI recipients through both orders of receipt delivery."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
RUST = HERE / "independent_orders.rs.in"
RECEIPT = "24f6d22eaa429d805af1fc34f3d409b3fd6e32068975b7c9b39a8b2d21116370"
EXPECTED = [
    "The original accepted, submitted and delivered its own record before the V2 socket opened",
    "V2 completed its addressed CLI request before original admission, then the original delivered its distinct record",
]


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def run(work,root,successor,service_helpers,weights):
    base = root / "proof/shared-responder-v2"
    sys.path[:0] = [str(successor),str(base/"delayed-prompt"),str(base)]
    import check_late_vector as old
    import check_independent_private_trial as trial
    import check_prompt_port as pins
    rec = successor/"independent-private-trial-evidence.json"
    if sha(rec)!=RECEIPT:
        raise ValueError("different independent-private trial receipt")
    expected = json.loads(rec.read_bytes())
    previous = base/"late-private-recipient-evidence.json"
    if sha(previous)!=expected["predecessor_sha256"]:
        raise ValueError("different delayed-private recipient receipt")
    for key,pin in json.loads(previous.read_bytes())["source_sha256"].items():
        if sha(root/key)!=pin:
            raise ValueError("different predecessor input "+key)
    cargo = old.stage_fixture(work,root,base)
    # The same extension order and sources as the strict successor graph.
    nodes = {}
    trial.independent.attach(cargo,nodes)
    article,deps = nodes["independent_private"]
    article.write_text(article.read_text()+"\npub mod cli_private_trial;\n")
    shutil.copyfile(trial.CALLER,article.with_name(trial.CALLER.name))
    cip = cargo / 'cli_input' / trial.CLI.name
    cip.parent.mkdir()
    shutil.copyfile(trial.CLI,cip)
    nodes["cli_input"] = (cip,trial.CLI_DEPS)
    nodes["independent_private"] = (article,(*deps,"cli_input"))
    trees = {n:trial.tools.sources.source_tree(p.parent) for n,(p,_) in nodes.items()}
    if trees!=expected["new_trees_sha256"]:
        raise ValueError("different verified successor source trees")
    for name,(src,deps) in nodes.items():
        if list(deps)!=expected["dependency_closure"][name]:
            raise ValueError("different verified imports for "+name)
        toml = (f'[package]\nname="{name}"\nversion="0.1.0"\nedition="2021"\n'
                f'[lib]\npath="{src.name}"\n[dependencies]\n'
                f'vstd={{path={json.dumps(str(root/".tools/verus-source/source/vstd"))}}}\n')
        toml += ''.join(f'{d}={{path="../{d}"}}\n' for d in deps if d!="tokenizer_std_specs")
        (src.parent/"Cargo.toml").write_text(toml)
    boundary = cargo/"confined_boundary/Cargo.toml"
    boundary.write_text(boundary.read_text()+'[features]\ndefault=["client-io"]\nclient-io=[]\n')
    manifest = cargo/"Cargo.toml"
    manifest.write_text(manifest.read_text()+''.join(f'{n}={{path="{n}"}}\n' for n in nodes))
    rust = cargo/"main.rs"
    current = rust.read_text()
    if current.count("struct Body(")!=1:
        raise ValueError("different precursor native fixture")
    stock=(base/"owned_application_vectors.rs").read_text()
    writer=stock[stock.index("fn wire<"):stock.index("\n}",stock.index("fn wire<"))+2]
    writer=old.once(writer,"App<'_, '_, '_, H>","App<'_, '_, '_, '_, H>")
    rust.write_text(current[:current.index("struct Body(")]+writer+"\n"+RUST.read_text())
    legacy = cargo/"legacy.rs"
    text = old.once(legacy.read_text(),'assert_eq!(body,b"private input");','assert_eq!(body,b"ZNR1\\0\\0\\0\\x02old");')
    legacy.write_text(text+service_helpers.read_text())
    subprocess.run(["cargo","metadata","--offline","--format-version=1"],cwd=cargo,check=True,stdout=subprocess.DEVNULL)
    chosen=pins.registry(cargo/"Cargo.lock")
    if not chosen or not chosen<=pins.registry(root/"tee/Cargo.lock"):
        raise ValueError("different registry package")
    subprocess.run(["cargo","build","--release","--quiet","--offline","--locked"],cwd=cargo,check=True)
    target=Path(os.environ.get("CARGO_TARGET_DIR",cargo/"target"))
    out=subprocess.check_output([target/"release/late-recipient",weights],timeout=120,text=True).splitlines()
    if out!=EXPECTED:
        raise ValueError("different returned private delivery coverage: "+repr(out))
    inputs=[Path(__file__).resolve(),RUST,service_helpers,trial.CALLER,trial.CLI,trial.independent.ARTICLE,
            trial.independent.ROUNDS,base/"delayed-prompt/check_late_vector.py",root/"tee/Cargo.lock"]
    return {"suites":out,"registry_packages":len(chosen),"successor_sha256":RECEIPT,"successor_trees":trees,
            "source_sha256":{q.name:sha(q) for q in inputs},"generated_sha256":{q.name:sha(q) for q in (rust,legacy)}}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--root",type=Path,default=Path.cwd())
    p.add_argument("--work",type=Path,required=True)
    p.add_argument("--successor",type=Path)
    p.add_argument("--service-helpers",type=Path,default=HERE/"original_vector_service.rs.in")
    p.add_argument("--weights",type=Path)
    a=p.parse_args()
    root=a.root.resolve()
    work=a.work.resolve()
    work.mkdir()
    print(json.dumps(run(work,root,(a.successor or root/"proof/shared-responder-v2").resolve(),a.service_helpers.resolve(),
                         (a.weights or root/".tools/qwen3/weights.bf16").resolve()),indent=2,sort_keys=True))
