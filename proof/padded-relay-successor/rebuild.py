"""Build the repository ARM64 relay from the selected tree in a new offline target."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
REV = '279da453aca102b93032d0f8c04a17916428483d'
VERUS = '078b7dde7f484c78bfc7b66a70f28ba171e6d3dd'
HOST = 'aarch64-unknown-linux-gnu'
TARGET = 'aarch64-unknown-linux-musl'
CANONICAL = Path('/tmp/fv-relay-successor/first')
ELF_SHA = '119e961aa340f839d66303a82c2fadfd3045f4a99b06589296f601c040dcd164'
INPUTS = ['Cargo.toml', 'tee', 'src', 'models', 'examples']


def output(*command, **kwargs):
    return subprocess.check_output(command, text=True, **kwargs).strip()


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def build(work, verus):
    if platform.machine() != 'aarch64' or platform.system() != 'Linux':
        raise ValueError('requires native ARM64 Linux')
    if output('git', '-C', verus, 'rev-parse', 'HEAD') != VERUS:
        raise ValueError('unexpected Verus source revision')
    if work != CANONICAL:
        raise ValueError(f'use an empty canonical build path {CANONICAL}')
    work.mkdir(mode=0o700, parents=True, exist_ok=False)
    source = work / 'source'
    source.mkdir()
    with tempfile.TemporaryFile() as archive:
        subprocess.run(['git', '-C', ROOT, 'archive', REV, *INPUTS], stdout=archive, check=True)
        archive.seek(0)
        subprocess.run(['tar', '-x', '-C', source], stdin=archive, check=True)
    (source / '.tools').mkdir()
    (source / '.tools/verus-source').symlink_to(verus, target_is_directory=True)
    env = {**os.environ, 'RUSTUP_TOOLCHAIN': '1.100.0', 'SOURCE_DATE_EPOCH': '0',
           'CARGO_BUILD_JOBS': '4', 'CARGO_TARGET_DIR': str(work / 'target')}
    toolchain = Path(output('rustc', '--print', 'sysroot', env=env))
    linker = toolchain / f'lib/rustlib/{HOST}/bin/rust-lld'
    env['CARGO_TARGET_AARCH64_UNKNOWN_LINUX_MUSL_LINKER'] = str(linker)
    env['CARGO_TARGET_AARCH64_UNKNOWN_LINUX_MUSL_RUSTFLAGS'] = (
        f'--remap-path-prefix={source}=/src --remap-path-prefix={work}=/build '
        f'--remap-path-prefix={Path.home()}/.cargo=/cargo')
    cmd = ['cargo', 'build', '--manifest-path', 'tee/Cargo.toml', '-p', 'confined-nitro',
           '--release', '--locked', '--offline', '--no-default-features', '--features', 'service',
           '--target', TARGET, '--bin', 'nitro-relay']
    subprocess.run(cmd, env=env, cwd=source, check=True)
    elf = work / 'target' / TARGET / 'release/nitro-relay'
    if ('AArch64' not in output('readelf', '-hW', elf)
            or 'INTERP' in output('readelf', '-lW', elf)
            or 'There is no dynamic section' not in output('readelf', '-dW', elf)):
        raise ValueError('unexpected relay ELF linkage')
    if digest(elf) != ELF_SHA:
        raise ValueError('rebuilt relay differs from selected binary')
    return {
        'canonical_build_path': str(CANONICAL),
        'elf': {'sha256': digest(elf), 'bytes': elf.stat().st_size},
        'source_commit': REV, 'source_trees': {n: output('git', '-C', ROOT, 'rev-parse', f'{REV}:{n}') for n in INPUTS},
        'sources_sha256': {n: digest(source / n) for n in ('tee/nitro/src/bin/relay.rs', 'tee/nitro/src/config.rs',
                                                           'tee/nitro/Cargo.toml', 'tee/Cargo.lock')},
        'rustc': output('rustc', '-vV', env=env).splitlines(), 'verus_commit': VERUS,
        'tools_sha256': {p.name: digest(p) for p in (toolchain/'bin/rustc', toolchain/'bin/cargo', linker)},
        'command': cmd, 'recipe_sha256': digest(Path(__file__)),
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('new_directory', type=Path)
    parser.add_argument('verus_checkout', type=Path)
    args = parser.parse_args()
    print(json.dumps(build(args.new_directory.resolve(), args.verus_checkout.resolve()), indent=2, sort_keys=True))
