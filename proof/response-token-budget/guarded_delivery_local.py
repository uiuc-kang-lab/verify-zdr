"""Exercise the guarded private-delivery entry point with the pinned local Qwen and Noise fixture."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

import check_guarded_delivery as proof
import selected_provider_local as source

HERE = Path(__file__).resolve().parent
PARENT = "9372f27a2bc5c0fb7088a78b0dde5858ab55fd006aac76584d8d14ffbb8de7e4"
BINARY = "guarded-private-delivery"
MARK = "Guarded private delivery completed"
MODULES = (*source.MODULES, "provider_origin", "offer_guard", "approved_provider", "provider_publication",
           "guarded_receipt_origin", "guarded_delivery")


def check(work, weights):
    sha = proof.prior.sha
    prior = proof.prior.authenticate("selected_provider_local-evidence.json", PARENT)
    cargo, model = source.fresh.base.stage(work, weights)
    main = cargo / "main.rs"
    edit = source.fresh.base.local.profiled.vectors.checked_once
    if sha(cargo / "old_noise.rs") != prior["native_primitive_adapter_sha256"] or sha(cargo / "old_memory.rs") != prior["native_memory_adapter_sha256"]:
        raise ValueError("different selected Noise fixture")
    if model["selected_model_sha256"] != prior["model_sha256"]:
        raise ValueError("different model")
    baseline = edit(main.read_text(), source.fresh.base.MARK, source.MARK)
    if hashlib.sha256(baseline.encode()).hexdigest() != prior["generated_main_sha256"]:
        raise ValueError("different selected application fixture")
    main.write_text(edit(baseline, source.MARK, MARK))
    manifest = cargo / "Cargo.toml"
    manifest.write_text(edit(manifest.read_text(), '[[bin]]\nname="late-recipient"', f'[[bin]]\nname="{BINARY}"'))
    fixture = HERE / "guarded_delivery_local.rs.in"
    shutil.copyfile(fixture, cargo / "deferred_local.rs")
    input_pins = {p.name: sha(p) for p in (Path(__file__), fixture)}
    certified = work / "driver"
    certified.mkdir()
    proof.stage(certified)
    pkg = cargo / "response_token_budget"
    for name in (*MODULES, "guarded_transport", "submission"):
        shutil.copyfile(certified / (name + ".rs"), pkg / (name + ".rs"))
    with (pkg / "lib.rs").open("a") as f:
        f.write("".join(f"pub mod {n};\n" for n in MODULES))
    with (pkg / "Cargo.toml").open("a") as f:
        for n in ("joint_environment", "ideal_port_boundary", "application_scheduler", "client_stream_io",
                  "query_driver", "issued_inputs", "approved_first"):
            f.write(f'{n}={{path="../{n}"}}\n')
    common = [f.name for f in certified.glob("*.rs") if f.name != "lib.rs" and (pkg / f.name).is_file()]
    pins = {name: sha(certified / name) for name in sorted(common)}
    def check_inputs():
        if (any(sha(pkg / n) != d for n,d in pins.items())
                or any(sha(HERE / n) != d for n,d in input_pins.items())
                or sha(cargo / "deferred_local.rs") != input_pins[fixture.name]):
            raise ValueError("changed native guarded driver inputs")
    check_inputs()
    subprocess.run(["cargo","metadata","--offline","--format-version=1"],cwd=cargo,check=True,stdout=subprocess.DEVNULL)
    inventory = source.fresh.base.local.profiled.native.previous.matched.selected.registry(cargo / "Cargo.lock")
    registry = hashlib.sha256(json.dumps(sorted(inventory),separators=(",",":")).encode()).hexdigest()
    if registry != prior["registry_sha256"]:
        raise ValueError("different registry source inventory")
    artifacts = subprocess.check_output(["cargo","build","--release","--offline","--locked","--quiet","--bin",BINARY,
                                        "--message-format=json-render-diagnostics"], cwd=cargo,text=True)
    binary, = [item["executable"] for item in map(json.loads,artifacts.splitlines()) if item.get("reason")=="compiler-artifact"
               and item["target"]["name"]==BINARY and item["executable"]]
    executable = work / BINARY
    shutil.copy2(binary, executable)
    lines = subprocess.check_output([executable, weights],cwd=cargo,text=True,timeout=600).splitlines()
    expected = source.RESULT.replace("selected_provider socket=", "guarded_delivery socket=")
    if lines != [expected,MARK]:
        raise ValueError(f"unexpected guarded private-delivery outcome {lines}")
    check_inputs()
    return {"schema":"guarded-scheduled-private-delivery/v1", "selected_fixture_sha256":PARENT,
            "guarded_dispatch_sha256":proof.BASE, "receipt_origin_sha256":proof.ORIGIN,
            "source_sha256":input_pins,"compiled_driver_sources_sha256":pins,"model_sha256":prior["model_sha256"],
            "arm_trees_sha256":model["arm_trees_sha256"],"registry_sha256":registry,
            "generated_main_sha256":sha(main),"native_primitive_adapter_sha256":sha(cargo / "old_noise.rs"),
            "native_memory_adapter_sha256":sha(cargo / "old_memory.rs"),"executions":lines}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights",type=Path,default=source.fresh.base.local.ROOT/".tools/qwen3/weights.bf16")
    args=parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="guarded-delivery-") as tmp:
        print(json.dumps(check(Path(tmp),args.weights.resolve()),sort_keys=True,indent=2))
