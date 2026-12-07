"""Reproduce the successor in an empty build directory at its canonical container path."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUILD = Path("/tmp/poll-source-replay")
SERVICE = Path("target/aarch64-unknown-linux-musl/release/nitro-service")
ACCOUNT = Path("/home/ssm-user")
CHECKOUT = ACCOUNT / "fv-zdr"
VERUS = ACCOUNT / "fv-zdr-vm2/.tools/verus-source"
IMAGE = "sha256:10e4e5c703ae64f9436e671f066cbd14bafc78b668f2ccc74d7ca2a24a2aa9f4"
ORIGINAL = HERE.parent / "padded-cancellation-observer/rebuild.py"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def tools_used():
    toolchain = Path.home() / ".rustup/toolchains/1.100.0-aarch64-unknown-linux-gnu"
    paths = [toolchain / "bin/rustc", toolchain / "bin/cargo",
             toolchain / "lib/rustlib/aarch64-unknown-linux-gnu/bin/rust-lld",
             *(Path("/usr/bin") / name for name in
               ("cc", "ar", "as", "ld.bfd", "nm", "strace", "python3"))]
    return {str(path): sha(path) for path in paths}


def build(output):
    tool_hashes = tools_used()
    output.mkdir(mode=0o700, parents=True, exist_ok=False)
    staged = output / "build"
    staged.mkdir()
    container_script = CHECKOUT / ORIGINAL.relative_to(ROOT)
    with tempfile.TemporaryDirectory(prefix="successor-cargo-") as temp:
        cache = Path(temp) / "cargo"
        # The frozen build uses public registry packages and local path dependencies.
        # Only the compiler launchers and offline registry enter its Cargo home.
        for name in ("bin", "registry"):
            shutil.copytree(Path.home() / ".cargo" / name, cache / name, symlinks=True)
        mounts = [(Path(name), Path(name), "ro") for name in ("/usr", "/lib", "/lib64", "/etc/alternatives")]
        mounts.extend([(ROOT, CHECKOUT, "ro"), (VERUS, VERUS, "ro"),
                       (Path.home() / ".rustup", ACCOUNT / ".rustup", "ro"),
                       (cache, ACCOUNT / ".cargo", "rw"), (staged, BUILD, "rw")])
        command = ["docker", "run", "--rm", "--pull=never", "--network", "none", "--cap-drop=ALL",
                   "--security-opt=no-new-privileges", "--user", f"{os.getuid()}:{os.getgid()}",
                   "-e", f"HOME={ACCOUNT}", "-e", f"PATH={ACCOUNT}/.cargo/bin:/usr/local/bin:/usr/bin:/bin",
                   "-w", str(CHECKOUT)]
        for source, target, mode in mounts:
            command.extend(["-v", f"{source}:{target}:{mode}"])
        command.extend([IMAGE, "/usr/bin/python3", "-B", str(container_script), str(BUILD), str(VERUS)])
        report = json.loads(subprocess.check_output(command))
    validate = runpy.run_path(str(HERE / "validate.py"))["validate"]
    checked = validate(staged / SERVICE)
    expected = json.loads((HERE.parent / "padded-cancellation-observer/rebuilt-machine-evidence.json").read_bytes())
    if report != expected:
        raise ValueError("rebuilt machine report differs from frozen successor receipt")
    if tool_hashes != tools_used():
        raise ValueError("host build tool changed during reproduction")
    return {
        "tools_sha256": tool_hashes,
        "elf": checked["observed_elf"],
        "build_report": report,
        "recipe_sha256": sha(Path(__file__)),
        "validator_sha256": sha(HERE / "validate.py"),
        "container_image_id": IMAGE,
        "working_directory": str(CHECKOUT),
        "container_build_directory": str(BUILD),
        "verus_commit": subprocess.check_output(["git", "-C", VERUS, "rev-parse", "HEAD"], text=True).strip(),
        "staged_protocol_sha256": sha(staged / "source/tee/nitro/src/protocol.rs"),
        "output": str(Path("build") / SERVICE),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("new_directory", type=Path, help="fresh output directory for the independent build")
    print(json.dumps(build(parser.parse_args().new_directory.resolve()), indent=2, sort_keys=True))
