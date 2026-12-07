#!/usr/bin/env python3
"""Explicit network-enabled, workspace-local CryptoVerif 2.13 bootstrap.

Never invoked by check.py. Automatic OCaml setup currently supports macOS arm64;
other hosts can provide an already installed OCaml 4.14.2 with --ocaml-bin.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import tarfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LOCAL = ROOT / '.tools/formal'
LOCK = json.loads((HERE / 'tools.lock.json').read_text())


def run(args, **kwargs):
    print('+ ' + ' '.join(map(str, args)), flush=True)
    subprocess.run(list(map(str, args)), check=True, **kwargs)


def download(spec, dest):
    if not dest.exists():
        temporary = dest.with_suffix(dest.suffix + '.download')
        run(['curl', '--fail', '--location', '--retry', '3', '--output', temporary, spec['url']])
        temporary.rename(dest)
    actual = hashlib.sha256(dest.read_bytes()).hexdigest()
    if actual != spec['sha256']:
        raise SystemExit(f'Checksum mismatch for {dest}: {actual}')


def verify_archived_sources(archive, directory):
    """Require every archived regular file to match, even on cached installs.

    Generated files not present in the archive are build outputs. None of the
    archived files is exempted: the current generator reproduces archived
    default libraries byte-for-byte, so they must match as well.
    """
    with tarfile.open(archive) as tf:
        for entry in tf.getmembers():
            if not entry.isfile():
                continue
            path = directory / entry.name
            if any(parent.is_symlink() for parent in (path, *path.parents)):
                raise SystemExit(f'Symlink in cached source path: {path}')
            if not path.is_file() or path.read_bytes() != tf.extractfile(entry).read():
                raise SystemExit(f'Cached source differs from pinned archive: {path}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ocaml-bin', type=Path)
    args = parser.parse_args()
    LOCAL.mkdir(parents=True, exist_ok=True)
    ocaml_bin = args.ocaml_bin
    if ocaml_bin is None:
        if (platform.system(), platform.machine()) != ('Darwin', 'arm64'):
            raise SystemExit('Provide --ocaml-bin with OCaml 4.14.2 on this host.')
        opam = LOCAL / 'bin/opam'
        opam.parent.mkdir(exist_ok=True)
        download(LOCK['opam_binary'], opam)
        opam.chmod(0o755)
        opam_root = LOCAL / 'opam'
        if not (opam_root / 'config').exists():
            run([opam, 'init', f'--root={opam_root}', '--bare', '--no-setup', '--yes'])
        ocaml_bin = opam_root / 'zdr-noise/bin'
        if not (ocaml_bin / 'ocamlopt').exists():
            run([opam, 'switch', 'create', f'--root={opam_root}', 'zdr-noise', '--empty', '--yes'])
            run([opam, 'switch', 'import', f'--root={opam_root}', '--switch=zdr-noise',
                 HERE / 'ocaml-switch.export', '--yes', '--jobs=6'])
    version = subprocess.check_output([ocaml_bin / 'ocamlopt', '-version'], text=True).strip()
    if version != LOCK['ocaml_version']:
        raise SystemExit(f'Expected OCaml {LOCK["ocaml_version"]}, found {version}')
    archive = LOCAL / 'cryptoverif2.13.tar.gz'
    download(LOCK['cryptoverif_archive'], archive)
    source = LOCAL / 'cryptoverif2.13'
    if not source.exists():
        with tarfile.open(archive) as tf:
            # The hash pins the archive; also reject path/symlink traversal.
            for entry in tf.getmembers():
                if entry.name.startswith('/') or '..' in Path(entry.name).parts or entry.issym() or entry.islnk():
                    raise SystemExit(f'Unsafe archive entry: {entry.name}')
            tf.extractall(LOCAL)
    verify_archived_sources(archive, LOCAL)
    env = dict(os.environ, PATH=f'{ocaml_bin.resolve()}{os.pathsep}{os.environ.get("PATH", "")}')
    run(['./build'], cwd=source, env=env)
    run(['./prepare'], cwd=source / 'examples/noiseNK', env=env)
    library = source / 'examples/noiseNK/mylib.cvl'
    library_hash = hashlib.sha256(library.read_bytes()).hexdigest()
    expected = LOCK['reference_hashes']['.tools/formal/cryptoverif2.13/examples/noiseNK/mylib.cvl']
    if library_hash != expected:
        raise SystemExit(f'Generated proof library changed: {library_hash}')
    print('Installed local CryptoVerif; check.py uses no network. Binary hash: '
          + hashlib.sha256((source / 'cryptoverif').read_bytes()).hexdigest())


if __name__ == '__main__':
    main()
