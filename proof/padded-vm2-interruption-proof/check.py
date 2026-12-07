"""Strictly rebuild the boundary and both VM2 articles and reject two semantic mutations."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
REPLAY = PROOF / "padded-vm2-interruptions"
TOOL_FILES = ("version.json", "verus", "rust_verify", "z3", "vstd.vir", "libvstd.rlib",
              "libverus_builtin.rlib", "libverus_builtin_macros", "libverus_state_machines_macros")


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(flags, cwd):
    result = subprocess.run(flags, cwd=cwd, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, timeout=1200)
    return result.returncode, result.stdout


def strict(flags, cwd):
    code, output = run(flags, cwd)
    count = re.search(r"^verification results:: ([1-9]\d*) verified, 0 errors$", output, re.M)
    if code or not count:
        raise ValueError(output[-14000:])
    return int(count[1])


def boundary(work, verus):
    directory = work / "boundary"
    directory.mkdir()
    flags = [verus, "--crate-name", "confined_boundary", "--crate-type", "lib", "--edition=2021",
             "--no-cheating", "--compile", "--num-threads", "3", "--rlimit", "100",
             "--triggers-mode", "silent", "--export", directory / "confined_boundary.vir",
             "--out-dir", directory, ROOT / "tee/boundary/src/lib.rs"]
    return directory, strict(flags, directory)


def stage(work, exports):
    completion = load("socket_completion", PROOF / "padded-socket-completion/check.py")
    private = completion.socket.exchange.parent.request_proof.parent
    endpoint = completion.socket.service.stage

    # The inherited entry point selects an archived platform-specific rlib. Use
    # the same endpoint sources and game with our freshly verified native import.
    def native_private_stage(_exports, directory):
        lib = endpoint.stage(directory, client_extension=PROOF / "padded-approved-session/approved.rs",
                             extra_modules=[PROOF / "padded-issued-session/issued.rs",
                                            private.HERE / "private_return.rs"])
        with lib.with_name("issued.rs").open("a") as file:
            file.write((PROOF / "padded-handler/handler.rs").read_text())
        private.add_game(lib)
        return lib, [private.HERE / "check.py", private.HERE / "private_return.rs"]

    with patch.object(private, "check", native_private_stage):
        lib, article, paths = completion.stage(exports, work)
    stage_socket = load("vm2_socket_stage", HERE / "stage_socket.py")
    stage_socket.install(lib, article)
    shutil.copyfile(HERE / "workers.rs", lib.with_name("vm2_workers.rs"))
    with lib.open("a") as file:
        file.write("\npub mod vm2_workers;\n")
    return lib, paths


def examples():
    sys.path.insert(0, str(REPLAY))
    try:
        audit = load("vm2_capture", REPLAY / "audit.py")
        record = json.loads((REPLAY / "evidence.json").read_bytes())
        audit.verify_report(record)
    finally:
        sys.path.pop(0)
    return [{"interrupted_worker": case["interrupted"], "cut": case["cut"],
             "response_width": len(bytes.fromhex(case["workers"][case["interrupted"]]["response_hex"])),
             "delivered_to": 1 - case["interrupted"]} for case in record["capture"]["cases"]], record["inputs_sha256"]


def verify_articles(lib, exports, verus, work):
    flags = [verus, "--crate-type", "rlib", "--num-threads", "1", "--rlimit", "50", "--triggers-mode",
             "silent", "--import", f"confined_boundary={exports}/confined_boundary.vir",
             "--extern", f"confined_boundary={exports}/libconfined_boundary.rlib"]
    verified = strict([*flags, "--no-cheating", "--compile", lib], work)
    workers = lib.with_name("vm2_workers.rs")
    controls = [
        ("accept_strict_prefix", lib.with_name("vm2_socket.rs"), "socket_route::completion::vm2_socket", "receive",
         "if !r.client.read_exact(&mut actual[..61474]){return Run{route:r,stage:Stage::ResponseReadStopped,wire,reply:None};}",
         "if !r.client.read_exact(&mut actual[..61474]){actual=wire;}"),
        ("deliver_survivor_to_interrupted_address", workers, "vm2_workers", "finish",
         "let full = client_poll(short.0, survivor, full_record);",
         "let full = client_poll(short.0, interrupted, full_record);"),
    ]
    rejected = []
    for name, path, module, function, before, after in controls:
        source = path.read_text()
        if source.count(before) != 1:
            raise ValueError(f"mutation anchor changed: {name}")
        path.write_text(source.replace(before, after))
        try:
            code, output = run([*flags, "--verify-only-module", module, "--verify-function", function, lib], work)
        finally:
            path.write_text(source)
        error = re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)", output, re.M)
        if (code != 1 or not error or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", output)
                or re.search(r"resource limit|timed out|internal error|^error\[E", output, re.I | re.M)):
            raise ValueError(f"{name}: {output[-6000:]}")
        rejected.append({"mutation": name, "target": f"{module}::{function}", "error": error[1]})
    return verified, rejected


def check(work):
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    tool_dir = Path(os.environ.get("ZDR_VERUS_TOOLS", verus.parent))
    toolkit = {}
    for name in TOOL_FILES:
        path = tool_dir / name
        if not path.is_file():
            candidates = list(tool_dir.glob(name + ".*"))
            if len(candidates) != 1:
                raise ValueError(f"missing verifier tool {name} under {tool_dir}")
            path = candidates[0]
        toolkit[path.name] = digest(path)
    rustc = Path(subprocess.check_output(["rustup", "which", "rustc"], text=True).strip())
    cases, archived = examples()
    paths = {ROOT / path for path in archived}
    paths.update((ROOT / "tee/boundary/src").rglob("*.rs"))
    paths.update([HERE / name for name in ("workers.rs", "socket.rs", "stage_socket.py", "check.py")])
    paths.update([REPLAY / "evidence.json", PROOF / "padded-joint-schedule/ideal.rs",
                  PROOF / "padded-socket-completion/evidence.json"])
    pins = {str(path.relative_to(ROOT)): digest(path) for path in paths}
    exports, boundary_count = boundary(work, verus)
    lib, parents = stage(work, exports)
    for path in parents:
        if str(path.relative_to(ROOT)) not in pins:
            raise ValueError(f"unstamped staging input {path}")
    count, rejected = verify_articles(lib, exports, verus, work)
    if any(digest(ROOT / path) != pin for path, pin in pins.items()):
        raise ValueError("source changed during verification")
    return {"source_base": "4f32d9dfef417bfba1822392ce42d6572dc74772",
            "strict_boundary_verified": boundary_count, "strict_socket_and_queue_verified": count,
            "strict_flags": ["--no-cheating", "--compile"], "mutation_controls": rejected,
            "examples": cases, "inputs_sha256": pins, "tools_sha256": toolkit, "rustc_sha256": digest(rustc),
            "fresh_boundary_exports_sha256": {name: digest(exports / name) for name in
                                              ("confined_boundary.vir", "libconfined_boundary.rlib")}}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(tmp)), indent=2, sort_keys=True))
