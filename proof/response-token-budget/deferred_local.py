"""Replay a genuine deferred CLI submission and a selected Qwen response on its own socket."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib

import local

HERE = Path(__file__).resolve().parent
PARENT = HERE / "local-evidence.json"
PARENT_SHA = "eaee0c81b380476da7d6b780a299e5fcf6195e05e1cc192b1514d450e1b9ae1b"
FIXTURE = HERE / "deferred_local.rs.in"
ADDITIONS = ("admission", "submission")
MARK = "Deferred CLI and selected Qwen completed one addressed offline session"
RESULT = "deferred socket=0 context=0 reads=2 request=hello token_ceiling=1 returned_header=0000001f response=Hello receipt_bytes=36 private_completions=1"
sha = local.profiled.sha


def stage(work, weights):
    if sha(PARENT) != PARENT_SHA:
        raise ValueError("different one-token local policy receipt")
    prior = json.loads(PARENT.read_bytes())
    if any(sha(HERE / k) != v for k, v in prior["source_sha256"].items()):
        raise ValueError("different qualified local policy sources")
    cargo, base = local.fixture(work, weights)
    local.attach(cargo)
    if any(sha(cargo / k) != v for k, v in prior["generated_sha256"].items()):
        raise ValueError("different authenticated local session fixture")
    pkg = cargo / "response_token_budget"
    for name in ADDITIONS:
        shutil.copyfile(HERE / f"{name}.rs", pkg / f"{name}.rs")
    with (pkg / "lib.rs").open("a") as stream:
        for name in ADDITIONS:
            stream.write(f"pub mod {name};\n")
    with (pkg / "Cargo.toml").open("a") as stream:
        for name in ("cli_input","client_stream"):
            stream.write(f'{name}={{path="../{name}"}}\n')
    shutil.copyfile(FIXTURE, cargo / "deferred_local.rs")
    edit = local.profiled.vectors.checked_once
    p = cargo / "main.rs"
    text = edit(p.read_text(), 'mod profiled {use super::*; include!("profiled_sessions.rs");}',
                'mod deferred_local {use super::*; include!("deferred_local.rs");}')
    text = edit(text,"    profiled::trials(&bytes, &model, d);","    deferred_local::run(&bytes, &model, d);")
    p.write_text(edit(text,local.MARK,MARK))
    return cargo, base


def check(work, weights):
    cargo, prior = stage(work, weights)
    subprocess.run(["cargo","metadata","--offline","--format-version=1"],cwd=cargo,check=True,stdout=subprocess.DEVNULL)
    packages = local.profiled.native.previous.matched.selected.registry(cargo / "Cargo.lock")
    fingerprint = hashlib.sha256(json.dumps(sorted(packages),separators=(",",":")).encode()).hexdigest()
    if (len(packages),fingerprint) != (prior["registry_packages"],prior["registry_sha256"]):
        raise ValueError("different Cargo source inventory")
    compiled = subprocess.check_output(["cargo","build","--release","--offline","--locked","--quiet",
        "--message-format=json-render-diagnostics"],cwd=cargo,text=True)
    executable, = [row["executable"] for row in map(json.loads,compiled.splitlines())
                   if row.get("reason")=="compiler-artifact" and row["target"]["name"]=="late-recipient" and row["executable"]]
    lines = subprocess.check_output([executable,weights],cwd=cargo,text=True,timeout=600).splitlines()
    if lines != [RESULT, MARK]:
        raise ValueError("different deferred application output " + repr(lines))

    pkg = cargo / "response_token_budget"
    for name in (*local.MODULES,*ADDITIONS):
        if sha(pkg / f"{name}.rs") != sha(HERE / f"{name}.rs"):
            raise ValueError("different compiled module "+name)
    if sha(cargo / "deferred_local.rs") != sha(FIXTURE):
        raise ValueError("different compiled session exercise")
    cli = Path(tomllib.loads((cargo/"cli_input/Cargo.toml").read_text())["lib"]["path"])
    return {
        "schema":"deferred-selected-one-token-session/v1", "local_policy_evidence_sha256":PARENT_SHA,
        "selected_model_sha256": prior["selected_model_sha256"], "registry_packages":len(packages),
        "registry_sha256":fingerprint, "executions":lines,
        "profiled_application_trees_sha256":prior["arm_trees_sha256"],
        "generated_main_sha256":sha(cargo/"main.rs"), "cli_input_sha256":sha(cli),
        "cli_prompt_read_cuts_sha256":sha(cli.with_name("prompt_read_cuts.rs")),
        "source_sha256":{p.name:sha(p) for p in (Path(__file__),FIXTURE,*[pkg/(name+".rs") for name in ADDITIONS])},
        "outcome":"One private completion returned true after receipt flush. The independently decrypted response "
                  "matched the submitted response operand byte for byte. Deferred retains its private record.",
    }


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights",type=Path,default=local.ROOT/".tools/qwen3/weights.bf16")
    args=parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="deferred-selected-") as tmp:
        evidence=check(Path(tmp),args.weights.resolve())
    print(json.dumps(evidence,indent=2,sort_keys=True))
