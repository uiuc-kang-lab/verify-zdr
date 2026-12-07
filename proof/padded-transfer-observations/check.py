"""Build and trace the existing VM2 fixture, returning payload-free syscall evidence."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import platform
import runpy
import shutil
import subprocess
import sys
import tempfile
from types import SimpleNamespace
from unittest.mock import patch

from audit import HERE, VM2, audit, require, sha


ROOT = HERE.parents[1]
FLAGS = ["-ff", "-qq", "-ttt", "-T", "-yy", "-xx", "-s", "65536", "-e", "trace=recvfrom,sendto,shutdown"]


def execute(work, checkout, binary):
    parent = checkout / VM2.relative_to(ROOT)
    pins = json.loads((VM2 / "evidence.json").read_bytes())["inputs_sha256"]
    for name, digest in pins.items():
        require(sha(checkout / name) == digest == sha(ROOT / name), "original VM2 source pin changed: " + name)
    sys.path.insert(0, str(parent))
    # The original runner imports a sibling module also named audit.
    saved = sys.modules.pop("audit", None)
    try:
        spec = importlib.util.spec_from_file_location("vm2_replay", parent / "replay.py")
        replay = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(replay)
    finally:
        if saved:
            sys.modules["audit"] = saved
    subprocess.run(["git", "diff", "--quiet", replay.SOURCE_COMMIT, "--", "tee", "Cargo.toml", "src",
                    ":(exclude)tee/release/**"], cwd=checkout, check=True)
    tracer = Path(shutil.which("strace")).resolve()
    command = [tracer, *FLAGS, "-o", work / "thread"]
    executed = []

    def invoke(argv, **kwargs):
        if len(argv) == 1 and Path(argv[0]).name == "vm2_interruptions":
            executed.append(sha(Path(argv[0])))
            argv = [*command, *argv]
        return subprocess.check_output(argv, **kwargs)

    capture = work / "capture.json"
    build = work / "build"
    build.mkdir()
    with patch.dict(os.environ, {"FV_VM2_TRACE": str(capture), "RUSTUP_TOOLCHAIN": "1.100.0"}):
        if binary:
            cred = runpy.run_path(str(checkout / "proof/padded-profile-replay/check.py"))
            cred["credentials"](build)
            env = dict(os.environ, FIXTURE_LEAF=str(build / "leaf"), FIXTURE_ROOT=str(build / "root"),
                       ISSUER=str(cred["HERE"] / "issuer.py"), VERIFY_ADAPTER=str(cred["AUTH"] / "issuer_offer_origin_fixture.py"))
            executed.append(sha(binary))
            rows = subprocess.check_output([*command, binary], env=env, text=True, timeout=120).splitlines()
        else:
            fixture = replay.joint.fixture
            # Preserve the original Cargo invocation. Wrap only execution of the resulting example.
            with patch.object(fixture.pooled.previous.fixture.fixture, "subprocess", SimpleNamespace(check_output=invoke)):
                result = fixture.run(build, "vm2_interruptions", replay.peer, [replay.SUMMARY], [])
            rows = result["rows"]
            require(all(pins.get(k) == v for k, v in result["inputs_sha256"].items()), "staging input changed")
    require(len(executed) == 1 and rows == [replay.SUMMARY], "unexpected fixture invocation or outcome")
    return {"build": "supplied binary" if binary else "fresh original offline locked Cargo build",
            "executable_sha256": executed[0], "vm2_source_commit": replay.SOURCE_COMMIT,
            "vm2_evidence_sha256": sha(VM2 / "evidence.json"), "strace_sha256": sha(tracer),
            "strace_version": subprocess.check_output([tracer, "-V"], text=True).splitlines()[0],
            "strace_flags": FLAGS, "system": platform.system(), "architecture": platform.machine(),
            "kernel": platform.release(), "fixture_stdout": rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fixture-checkout", type=Path, default=ROOT,
                        help="checkout with bootstrapped .tools and identical VM2 inputs")
    parser.add_argument("--binary", type=Path, help="trace an existing VM2 fixture instead of building it")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        run = execute(work, args.fixture_checkout.resolve(), args.binary.resolve() if args.binary else None)
        cases = audit(work)
        print(json.dumps({"run": run, "cases": cases,
                          "inputs_sha256": {p.name: sha(p) for p in (HERE / "audit.py", HERE / "check.py")}},
                         indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
