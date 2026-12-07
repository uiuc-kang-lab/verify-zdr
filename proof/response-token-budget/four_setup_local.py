"""Run every setup of the two-bit native workload through the verified batch tally."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

import fresh_local as fresh

HERE = Path(__file__).resolve().parent
PARENT_SHA = "2aa6b85a164780ff18a96a0ff2638e3f6ead99307ead38c2c5ab3f49c03f531e"
MARK = "All four uniform setup assignments scored"
BINARY = "four-setup-source"
OUTCOMES = [
    {"bits": "00", "case": "enabled", "weight": 1, "header": "00000020", "raw_length": 32, "vote": 1},
    {"bits": "01", "case": "quiet", "weight": 1, "header": "empty", "raw_length": None, "vote": 0},
    {"bits": "10", "case": "denied", "weight": 1, "issued": "absent", "raw_length": None, "vote": 0},
    {"bits": "11", "case": "unavailable", "weight": 1, "issued": "absent", "raw_length": None, "vote": 0},
]

def check(work, weights):
    parent = HERE / "fresh_local-evidence.json"
    sha = fresh.base.sha
    if sha(parent) != PARENT_SHA:
        raise ValueError("different fresh source fixture")
    prior = json.loads(parent.read_bytes())
    if any(sha(HERE / n) != pin for n, pin in prior["source_sha256"].items()):
        raise ValueError("different enrolled fresh source")
    cargo, enrolled = fresh.base.stage(work, weights)
    main = cargo / "main.rs"
    edit = fresh.base.local.profiled.vectors.checked_once
    text = edit(main.read_text(), "if audit.quiet && c==2 {return None;}", "if audit.quiet && c==1 {return None;}")
    text = edit(text, fresh.base.MARK, fresh.MARK)
    if hashlib.sha256(text.encode()).hexdigest() != prior["generated_main_sha256"]:
        raise ValueError("different generated enrollment program")
    main.write_text(edit(text, fresh.MARK, MARK))
    manifest = cargo / "Cargo.toml"
    manifest.write_text(edit(manifest.read_text(), '[[bin]]\nname="late-recipient"', f'[[bin]]\nname="{BINARY}"'))
    fixture = HERE / "four_setup_local.rs.in"
    shutil.copyfile(fixture, cargo / "deferred_local.rs")
    package = cargo / "response_token_budget"
    modules = (*fresh.MODULES, "fresh_batch", "four_setup")
    files = [HERE / (name + ".rs") for name in modules]
    pins = {p.name: sha(p) for p in (Path(__file__), fixture, *files)}
    for file in files:
        shutil.copyfile(file, package / file.name)
    fresh.strengthen(package / "submission.rs")
    with (package / "lib.rs").open("a") as lib:
        lib.write("".join(f"pub mod {name};\n" for name in modules))
    with (package / "Cargo.toml").open("a") as manifest:
        for name in ("joint_environment", "ideal_port_boundary", "application_scheduler", "client_stream_io"):
            manifest.write(f'{name}={{path="../{name}"}}\n')
    subprocess.run(["cargo", "metadata", "--offline", "--format-version=1"], cwd=cargo,
                   check=True, stdout=subprocess.DEVNULL)
    inventory = fresh.base.local.profiled.native.previous.matched.selected.registry(cargo / "Cargo.lock")
    registry = hashlib.sha256(json.dumps(sorted(inventory), separators=(",", ":")).encode()).hexdigest()
    if registry != prior["registry_sha256"] or enrolled["selected_model_sha256"] != prior["model_sha256"]:
        raise ValueError("different registry or selected model")
    build = subprocess.check_output(["cargo", "build", "--release", "--offline", "--locked", "--quiet",
        "--bin", BINARY, "--message-format=json-render-diagnostics"], cwd=cargo, text=True)
    binary, = [v["executable"] for v in map(json.loads, build.splitlines()) if v.get("reason")=="compiler-artifact"
               and v["target"]["name"]==BINARY and v["executable"]]
    executable = work / BINARY
    shutil.copy2(binary, executable)
    output = subprocess.check_output([executable, weights], cwd=cargo, timeout=600, text=True).splitlines()
    expected = []
    for row in OUTCOMES:
        read = f"header={row['header']}" if 'header' in row else "issued=absent"
        length = row["raw_length"] if row["raw_length"] is not None else "absent"
        expected.append(f"source setup={row['bits']} case={row['case']} weight=1 {read} raw_length={length} vote={row['vote']}")
    if output != [*expected, "four-case source total=4 published=1 failed=3", MARK]:
        raise ValueError(f"unexpected four-case source population {output}")
    if any(sha(HERE/name) != pin for name,pin in pins.items()) or any(sha(package/f.name) != pins[f.name] for f in files):
        raise ValueError("workload source changed during replay")
    if sha(cargo / "deferred_local.rs") != pins[fixture.name]:
        raise ValueError("different staged workload fixture")
    return {"schema": "fresh-four-setup-source/v1", "fresh_fixture_sha256": PARENT_SHA,
            "source_sha256": pins, "generated_main_sha256": sha(main), "model_sha256": prior["model_sha256"],
            "registry_sha256": registry, "setup_bits": 2, "outcomes": OUTCOMES,
            "source_weight": 4, "source_accepting_weight": 1, "source_failure_weight": 3}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights", type=Path, default=fresh.base.local.ROOT / ".tools/qwen3/weights.bf16")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="four-setup-local-") as directory:
        print(json.dumps(check(Path(directory), args.weights.resolve()), indent=2, sort_keys=True))
