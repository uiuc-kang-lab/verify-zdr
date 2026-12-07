"""Build the service half of the pinned padded overlay and test its linked poll callback."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
BASE=HERE.parent/"padded-arm64"
TARGET="aarch64-unknown-linux-musl"


def run(work,verus_source):
    work=work.resolve();src=work/"source";src.mkdir(parents=True)
    inputs=runpy.run_path(str(HERE/"source.py"))["verify"]()
    b=runpy.run_path(str(BASE/"build.py"))
    tee=b["replay"].stage(src)
    staged=tee/"nitro/src/protocol.rs"
    text=staged.read_text()
    for name,file in [("request(","request.in"),("serve_model<","service.in")]:
        text=b["install_body"](text,name,(BASE/file).read_text())
    staged.write_text(text)
    receipt=json.loads((BASE/"evidence.json").read_bytes())
    assert hashlib.sha256(staged.read_bytes()).hexdigest()==receipt["staged_protocol_sha256"]
    old=src/".tools";old.unlink();old.mkdir()
    (old/"verus-source").symlink_to(verus_source.resolve())
    env=dict(os.environ,RUSTUP_TOOLCHAIN="1.100.0",SOURCE_DATE_EPOCH="0",CARGO_TARGET_DIR=str(work/"target"))
    sysroot=Path(subprocess.check_output(["rustc","--print","sysroot"],text=True,env=env).strip())
    info=subprocess.check_output(["rustc","-vV"],text=True,env=env)
    host=next(line.split(": ",1)[1] for line in info.splitlines() if line.startswith("host: "))
    env.update(CARGO_TARGET_AARCH64_UNKNOWN_LINUX_MUSL_LINKER=str(sysroot/"lib/rustlib"/host/"bin/rust-lld"),
               CARGO_TARGET_AARCH64_UNKNOWN_LINUX_MUSL_RUSTFLAGS=f"--remap-path-prefix={src}=/src --remap-path-prefix={work}=/build")
    subprocess.run(["cargo","build","--manifest-path",tee/"Cargo.toml","--locked","--offline","--release","--target",TARGET,
                    "-p","confined-nitro","--no-default-features","--features","service","--bin","nitro-service"],
                   cwd=src,env=env,check=True)
    elf=work/"target"/TARGET/"release/nitro-service"
    report=runpy.run_path(str(HERE/"machine.py"))["inspect"](elf,False)
    report["rustc"]=info.splitlines()
    for path in [*inputs,HERE/"rebuild.py",HERE/"source.py"]:
        report["inputs_sha256"][str(path.relative_to(ROOT))]=hashlib.sha256(path.read_bytes()).hexdigest()
    return report


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("new_work_directory",type=Path);cli.add_argument("verus_source",type=Path)
    args=cli.parse_args()
    print(json.dumps(run(args.new_work_directory,args.verus_source),sort_keys=True,indent=2))
