"""Replay a fresh Qwen session through the selected enrolled Noise transport."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

import fresh_local as fresh

HERE = Path(__file__).resolve().parent
RECORD = HERE / "fresh_local-evidence.json"
PARENT = "2aa6b85a164780ff18a96a0ff2638e3f6ead99307ead38c2c5ab3f49c03f531e"
MODULES = (*fresh.MODULES, "source_cipher", "selected_provider")
RESULT = ("selected_provider socket=0 context=0 setup_calls=2 prompt_reads=2 request_granted=true "
          "header=00000020 response=Hello! receipt_bytes=36 private_completions=1 vote=true")
MARK = "Selected enrolled provider completed one fresh session"


def check(work, weights):
    sha = fresh.base.sha
    if sha(RECORD) != PARENT:
        raise ValueError("different fresh session receipt")
    parent = json.loads(RECORD.read_bytes())
    for name, expected in parent["source_sha256"].items():
        if sha(HERE / name) != expected:
            raise ValueError("different fresh session source " + name)
    cargo, model = fresh.base.stage(work, weights)
    main = cargo / "main.rs"
    deferred = json.loads((HERE / "deferred_local-evidence.json").read_bytes())
    if sha(main) != deferred["generated_main_sha256"]:
        raise ValueError("different deferred fixture")
    package = cargo / "response_token_budget"
    fixture = HERE / "selected_provider_local.rs.in"
    files = [HERE / (name + ".rs") for name in MODULES]
    sources = [Path(__file__).resolve(), fixture, *files]
    pins = {p.name: sha(p) for p in sources}
    for p in files:
        shutil.copyfile(p, package / p.name)
    fresh.strengthen(package / "submission.rs")
    if sha(package / "submission.rs") != parent["strengthened_submission_sha256"]:
        raise ValueError("different submission contract")
    with (package / "lib.rs").open("a") as f:
        f.write("".join(f"pub mod {name};\n" for name in MODULES))
    with (package / "Cargo.toml").open("a") as f:
        for name in ("joint_environment", "ideal_port_boundary", "application_scheduler", "client_stream_io", "query_driver", "issued_inputs"):
            f.write(f'{name}={{path="../{name}"}}\n')
    shutil.copyfile(fixture, cargo / "deferred_local.rs")
    main.write_text(fresh.base.local.profiled.vectors.checked_once(main.read_text(), fresh.base.MARK, MARK))
    subprocess.run(["cargo","metadata","--offline","--format-version=1"], cwd=cargo, check=True, stdout=subprocess.DEVNULL)
    inventory = fresh.base.local.profiled.native.previous.matched.selected.registry(cargo / "Cargo.lock")
    fingerprint = hashlib.sha256(json.dumps(sorted(inventory),separators=(",",":")).encode()).hexdigest()
    if fingerprint != parent["registry_sha256"]:
        raise ValueError("different crate inventory")
    output = subprocess.check_output(["cargo","build","--release","--offline","--locked","--quiet","--bin","late-recipient",
                                      "--message-format=json-render-diagnostics"], cwd=cargo, text=True)
    binary, = [r["executable"] for r in map(json.loads,output.splitlines())
               if r.get("reason")=="compiler-artifact" and r["target"]["name"]=="late-recipient" and r["executable"]]
    # Other staged sessions can share Cargo's cache and its binary target name.
    saved = work / "selected-bin" / "late-recipient"
    saved.parent.mkdir()
    shutil.copy2(binary, saved)
    lines = subprocess.check_output([saved, weights], cwd=cargo, text=True, timeout=600).splitlines()
    if lines != [RESULT,MARK] or pins != {p.name: sha(p) for p in sources}:
        raise ValueError(f"different selected provider run or changing inputs: {lines}")
    if any(sha(package / p.name) != pins[p.name] for p in files) or sha(cargo / "deferred_local.rs") != pins[fixture.name]:
        raise ValueError("different compiled sources")
    return {"schema":"selected-provider-fresh-session/v1", "fresh_local_evidence_sha256":PARENT,
            "model_sha256":model["selected_model_sha256"], "source_sha256":pins, "registry_sha256":fingerprint,
            "arm_trees_sha256":parent["arm_trees_sha256"], "native_primitive_adapter_sha256":sha(cargo/"old_noise.rs"), "native_memory_adapter_sha256":sha(cargo/"old_memory.rs"),
            "generated_main_sha256":sha(main), "executions":lines}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights",type=Path,default=fresh.base.local.ROOT/".tools/qwen3/weights.bf16")
    opts=parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="selected-provider-local-") as tmp:
        print(json.dumps(check(Path(tmp),opts.weights.resolve()),indent=2,sort_keys=True))
