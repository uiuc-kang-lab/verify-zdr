"""Exercise a reserved party in the native mixed roster before and after its first return."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SNOW = ROOT / "tee/vendor/snow"


ADAPTER = HERE.parent / "padded-corrupt-peer-callback/snow.rs"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def registry(lock):
    return {(p["name"], p["version"], p["checksum"]) for p in tomllib.loads(lock.read_text())["package"] if "checksum" in p}


def run(work):
    (work / "src").mkdir()
    shutil.copyfile(HERE / "vectors.rs", work / "src/main.rs")
    shutil.copyfile(ADAPTER, work / "src/adapter.rs")
    shutil.copyfile(HERE / "native_run.rs", work / "src/native_run.rs")
    (work / "Cargo.toml").write_text(f"""[package]
name="registered-run"
version="0.1.0"
edition="2021"
[dependencies]
snow={{path={json.dumps(str(SNOW))},default-features=false,features=["default-resolver","use-chacha20poly1305","use-curve25519","use-sha2","use-getrandom"]}}
""")
    lock=work/"Cargo.lock"
    shutil.copyfile(ROOT/"tee/Cargo.lock",lock)
    env=dict(os.environ,RUSTUP_TOOLCHAIN="1.100.0")
    def cargo(*args):
        return subprocess.run(["cargo",*args],cwd=work,env=env,text=True,check=True,capture_output=True).stdout.strip()
    cargo("build","--release","--offline")
    if not registry(lock)<=registry(ROOT/"tee/Cargo.lock"):
        raise ValueError("native dependencies differ from tee/Cargo.lock")
    result=cargo("run","--release","--offline","--locked","--quiet")
    if result!="2 provisioned NK trials, 2 unrelated calls, 2 authenticated callbacks and 2 spent-channel retries":
        raise ValueError(result)
    sources=[HERE/"vectors.rs",ADAPTER,HERE/"native_run.rs",HERE/"native.py",ROOT/"tee/Cargo.lock",
             SNOW/"Cargo.toml",SNOW/"build.rs",*sorted((SNOW/"src").rglob("*.rs"))]
    return {"execution":result,"registry_packages":len(registry(lock)),"inputs_sha256":{
        str(p.relative_to(ROOT)):digest(p) for p in sources}}


if __name__=="__main__":
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(run(Path(directory)),indent=2,sort_keys=True))
