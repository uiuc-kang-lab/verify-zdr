"""Build the unsigned client at the selected native OpenSSL configuration path."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import runpy
import subprocess

from restore import check_client, ELF_SHA, ELF_SIZE, HERE

ROOT = HERE.parents[1]
BASE = Path('/tmp/fv-client-successor')
WORK = BASE / 'canonical'
TARGET = 'aarch64-unknown-linux-musl'
VERUS_COMMIT = '078b7dde7f484c78bfc7b66a70f28ba171e6d3dd'
HEADERS = BASE / 'headers/usr/include/aarch64-linux-musl'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def output(*command, **kwargs):
    return subprocess.check_output(command, text=True, **kwargs).strip()


def tree(directory):
    digest = hashlib.sha256()
    for path in sorted(directory.rglob('*')):
        if path.is_file():
            digest.update(f'{sha(path)}  {path.relative_to(directory)}\n'.encode())
    return digest.hexdigest()


def build(verus):
    if platform.machine() != 'aarch64' or platform.system() != 'Linux':
        raise ValueError('requires native AArch64 Linux')
    if output('git', '-C', verus, 'rev-parse', 'HEAD') != VERUS_COMMIT:
        raise ValueError('Verus source revision mismatch')
    original = HERE.parent / 'padded-arm64'
    receipt_path = original / 'evidence.json'
    if sha(receipt_path) != '5e479bcdf726d388de851a4b79a927793e319e78e5e9b3ec584bcac09a4b0c54':
        raise ValueError('historical source receipt mismatch')
    receipt = json.loads(receipt_path.read_bytes())
    for name, expected in receipt['inputs_sha256'].items():
        if sha(ROOT / name) != expected:
            raise ValueError(name)
    overlay = runpy.run_path(str(original / 'build.py'))
    replay = overlay['replay']
    parents = json.loads((HERE.parent / 'padded-session-replay/evidence.json').read_bytes())
    if replay.source_pins(ROOT / 'tee/nitro/local-validation.json') != parents['source_sha256']:
        raise ValueError('transitive staged source mismatch')
    deb = BASE / 'musl-dev.deb'
    if sha(deb) != '384ea029e3694baac696d3993d93246f9a4b3741c493697e1ceb7256d8820748':
        raise ValueError('musl-dev package mismatch')
    src = WORK / 'source'
    WORK.mkdir(mode=0o700, exist_ok=False)
    src.mkdir()
    tee = replay.stage(src)
    proto = tee / 'nitro/src/protocol.rs'
    text = proto.read_text()
    for name, filename in [('request(', 'request.in'), ('serve_model<', 'service.in')]:
        text = overlay['install_body'](text, name, (original / filename).read_text())
    proto.write_text(text)
    if sha(proto) != receipt['staged_protocol_sha256']:
        raise ValueError('staged protocol mismatch')
    tools = src / '.tools'
    tools.unlink()
    tools.mkdir()
    (tools / 'verus-source').symlink_to(verus)
    include = WORK / 'linux-headers'
    include.mkdir()
    for name in ('asm', 'asm-generic', 'linux'):
        (include / name).symlink_to(Path('/usr/include') / name)
    gcc_headers = Path('/usr/lib/gcc/aarch64-amazon-linux/11/include')
    cc = WORK / 'musl-cc'
    cc.write_text(f'#!/bin/sh\nexec /usr/bin/gcc -nostdinc -isystem {gcc_headers} '
                  f'-isystem {HEADERS} -isystem {include} -ffile-prefix-map={WORK}=/build "$@"\n')
    cc.chmod(0o755)
    perl_paths = [BASE / 'perl-root' / name for name in ('usr/share/perl5/vendor_perl', 'usr/share/perl5',
                                                         'usr/lib64/perl5/vendor_perl', 'usr/lib64/perl5')]
    env = {**os.environ, 'RUSTUP_TOOLCHAIN': '1.100.0', 'SOURCE_DATE_EPOCH': '0',
           'CARGO_TARGET_DIR': str(WORK / 'target'), 'CC_aarch64_unknown_linux_musl': str(cc),
           'AR_aarch64_unknown_linux_musl': '/usr/bin/ar', 'RANLIB_aarch64_unknown_linux_musl': '/usr/bin/ranlib',
           'OPENSSL_STATIC': '1', 'CARGO_BUILD_JOBS': '6', 'PERL5LIB': ':'.join(map(str, perl_paths))}
    env.pop('OPENSSL_NO_VENDOR', None)
    sysroot = Path(output('rustc', '--print', 'sysroot', env=env))
    linker = sysroot / 'lib/rustlib/aarch64-unknown-linux-gnu/bin/rust-lld'
    env.update(CARGO_TARGET_AARCH64_UNKNOWN_LINUX_MUSL_LINKER=str(linker),
               CARGO_TARGET_AARCH64_UNKNOWN_LINUX_MUSL_RUSTFLAGS=
               f'--remap-path-prefix={src}=/src --remap-path-prefix={WORK}=/build --remap-path-prefix={Path.home()}/.cargo=/cargo')
    subprocess.run(['cargo', 'build', '--manifest-path', tee / 'Cargo.toml', '--locked', '--offline', '--release',
                    '--target', TARGET, '-p', 'confined-nitro', '--no-default-features', '--features', 'client',
                    '--bin', 'nitro-client'], env=env, cwd=src, check=True)
    elf = WORK / 'target' / TARGET / 'release/nitro-client'
    check_client(elf.read_bytes())
    if ('AArch64' not in output('readelf', '-hW', elf) or 'INTERP' in output('readelf', '-lW', elf)
            or 'There is no dynamic section' not in output('readelf', '-dW', elf)):
        raise ValueError('unexpected ELF linkage')
    binaries = [sysroot / 'bin/rustc', sysroot / 'bin/cargo', linker,
                *(Path('/usr/bin') / n for n in ('gcc', 'ar', 'ranlib', 'as', 'make', 'perl'))]
    return {'client': {'bytes': ELF_SIZE, 'sha256': ELF_SHA}, 'target': TARGET, 'verus_commit': VERUS_COMMIT,
            'source_pins': receipt['inputs_sha256'], 'staged_protocol_sha256': sha(proto),
            'musl_dev_package_sha256': sha(deb), 'musl_headers_tree_sha256': tree(HEADERS),
            'rustc': output('rustc', '-vV', env=env).splitlines(), 'canonical_build_directory': str(WORK),
            'tool_sha256': {str(p): sha(p) for p in binaries}, 'recipe_sha256': sha(Path(__file__))}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('verus_checkout', type=Path)
    print(json.dumps(build(parser.parse_args().verus_checkout.resolve()), indent=2, sort_keys=True))
