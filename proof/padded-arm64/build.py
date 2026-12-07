"""Build unsigned ARM64 Linux client and service binaries with the fixed-cap profile."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REPLAY = HERE.parent / 'padded-session-replay'
spec = importlib.util.spec_from_file_location('padded_session_replay', REPLAY / 'check.py')
replay = importlib.util.module_from_spec(spec)
spec.loader.exec_module(replay)


def install_body(text, name, body):
    marker = 'pub fn ' + name
    if text.count(marker) != 1:
        raise ValueError(marker)
    start = text.index('{', text.index(marker)) + 1
    end = text.index('\n}', start)
    return text[:start] + '\n' + body.rstrip() + text[end:]


def build(directory, sysroot):
    src = directory / 'source'
    src.mkdir(parents=True)
    tee = replay.stage(src)
    (src / 'scripts').symlink_to(ROOT / 'scripts')
    path = tee / 'nitro/src/protocol.rs'
    text = path.read_text()
    for name, filename in [('request(', 'request.in'), ('serve_model<', 'service.in')]:
        text = install_body(text, name, (HERE / filename).read_text())
    path.write_text(text)
    subprocess.run(['git', 'init', '-q', src], check=True)
    env = {**os.environ, 'CARGO_TARGET_DIR': str(directory / 'target'), 'SOURCE_DATE_EPOCH': '0'}
    subprocess.run([ROOT / 'experiments/arm64-client/build.sh', src, sysroot, directory/'client-build'], env=env, check=True)
    target = 'aarch64-unknown-linux-musl'
    rust_root = Path(subprocess.check_output(['rustc','--print','sysroot'],text=True).strip())
    env.update({'CARGO_TARGET_AARCH64_UNKNOWN_LINUX_MUSL_LINKER':str(rust_root/'lib/rustlib/x86_64-unknown-linux-gnu/bin/rust-lld'),
                'CC_aarch64_unknown_linux_musl':env.get('CLANG','clang'),
                'CARGO_TARGET_AARCH64_UNKNOWN_LINUX_MUSL_RUSTFLAGS':f'--remap-path-prefix={src}=/src --remap-path-prefix={directory}=/build'})
    subprocess.run(['cargo','build','--manifest-path',tee/'Cargo.toml','--locked','--offline','--release','--target',target,
                    '-p','confined-nitro','--no-default-features','--features','service','--bin','nitro-service'],
                   cwd=src,env=env,check=True)
    bins = {}
    for name in ['nitro-client','nitro-service']:
        binary = directory/'target'/target/'release'/name
        header = subprocess.check_output(['readelf','-h',binary],text=True)
        sections = subprocess.check_output(['readelf','-l',binary],text=True)
        if 'AArch64' not in header or 'INTERP' in sections:
            raise ValueError(name + ' is not a static ARM64 executable')
        bins[name] = {'sha256':replay.fixture.sha(binary),'bytes':binary.stat().st_size}
    pins=[HERE/'build.py', HERE/'request.in', HERE/'service.in', REPLAY/'check.py', ROOT/'tee/nitro/src/protocol.rs',
          ROOT/'tee/nitro/src/bin/client.rs', ROOT/'tee/nitro/src/bin/service.rs', ROOT/'tee/Cargo.lock',
          ROOT/'experiments/arm64-client/build.sh', REPLAY/'evidence.json']
    return {'artifacts':bins,'target':target,'staged_protocol_sha256':replay.fixture.sha(path),
            'inputs_sha256':{str(p.relative_to(ROOT)):replay.fixture.sha(p) for p in pins}}


if __name__ == '__main__':
    print(json.dumps(build(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve()),sort_keys=True,indent=2))
