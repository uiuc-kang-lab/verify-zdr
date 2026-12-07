"""Compile the checked observer as ordinary Rust and exercise interleaved selections."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check():
    toolkit = Path(os.environ["ZDR_VERUS"]).resolve().parent
    rustc = shutil.which("rustc")
    version = subprocess.check_output([rustc, "--version"], text=True).strip()
    names = ["driver.rs", "driver-native.rs", "driver-native.py", "routing.rs"]
    pins = {name: digest(HERE / name) for name in names}
    with tempfile.TemporaryDirectory() as directory:
        exe = Path(directory) / "routing_fixture"
        subprocess.run([rustc, "--edition=2021", "--crate-name", "routing_fixture",
                        "-L", f"dependency={toolkit}", "--extern", f"vstd={toolkit}/libvstd.rlib",
                        HERE / "driver-native.rs", "-o", exe], check=True)
        out = subprocess.check_output([exe], text=True).strip()
    if out != "16 addressed events and 3-event bounded replay passed":
        raise ValueError(out)
    if any(digest(HERE / name) != pin for name, pin in pins.items()):
        raise ValueError("input changed during replay")
    return {"fixture": "deterministic in-memory public transcripts", "result": out,
            "compiler": version, "libvstd_sha256": digest(toolkit / "libvstd.rlib"),
            "inputs_sha256": pins}


if __name__ == "__main__":
    print(json.dumps(check(), sort_keys=True, indent=2))
