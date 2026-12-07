#!/usr/bin/env python3
"""Explicit network-enabled bootstrap for the pinned upstream crypto proof replay.

Installs only below --directory (default .tools/crypto-reuse). Does not change
global Git configuration, shell profiles, host package managers, or production
dependencies. check.py is deliberately separate and never downloads anything.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def run(argv, **kwargs):
    print('+ ' + ' '.join(map(str, argv)), flush=True)
    return subprocess.run(list(map(str, argv)), check=True, **kwargs)


def digest(path):
    # Darwin sys/stat.h defines SF_DATALESS as 0x40000000. Such a cloud-managed
    # placeholder can block indefinitely on read, or be unreadable to Lean's
    # mapped module loader. Do not treat its apparent size as local contents.
    if platform.system() == 'Darwin' and getattr(path.stat(), 'st_flags', 0) & 0x40000000:
        raise SystemExit(f'Dataless file cannot be validated locally: {path}; '
                         'install the pinned distribution in a non-synced local directory')
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def checkout(spec, path, env):
    if not re.fullmatch(r'[0-9a-f]{40}', spec['commit']):
        raise SystemExit('Repository requires a full immutable commit pin')
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.is_symlink() and not path.exists():
        raise SystemExit(f'{path}: dangling checkout link; refusing to replace it')
    if not path.exists():
        with tempfile.TemporaryDirectory(prefix=path.name + '-staging-', dir=path.parent) as staging:
            candidate = Path(staging) / 'checkout'
            run(['git', 'init', candidate], env=env)
            run(['git', '-C', candidate, 'remote', 'add', 'origin', spec['url']], env=env)
            run(['git', '-C', candidate, 'fetch', '--depth', '1', 'origin', spec['commit']], env=env)
            run(['git', '-C', candidate, 'checkout', '--detach', spec['commit']], env=env)
            if path.exists() or path.is_symlink():
                raise SystemExit(f'{path}: checkout appeared during download; refusing to replace it')
            candidate.rename(path)
    top = subprocess.check_output(['git', '-C', path, 'rev-parse', '--show-toplevel'], text=True, env=env).strip()
    if Path(top).resolve() != path.resolve():
        raise SystemExit(f'{path}: not the root of the pinned checkout')
    commit = subprocess.check_output(['git', '-C', path, 'rev-parse', 'HEAD'], text=True, env=env).strip()
    if commit != spec['commit']:
        raise SystemExit(f'{path}: expected {spec["commit"]}, found {commit}; refusing to reset it')
    changed = subprocess.check_output(['git', '-C', path, 'status', '--porcelain', '--untracked-files=all'], text=True, env=env)
    if changed:
        raise SystemExit(f'{path}: source checkout changed; refusing to overwrite it')


def link_directory(path, destination):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists() or path.is_symlink():
        if path.resolve() != destination.resolve():
            raise SystemExit(f'{path}: already points elsewhere; refusing to replace it')
    else:
        path.symlink_to(destination.resolve(), target_is_directory=True)


def process_tar_stream(stream, directory, name, cached, progress=None):
    """Validate every cached entry or extract a fresh tree from one tar stream.

    The caller authenticates the compressed archive before calling this and
    checks decompressor exit status afterward. Draining beyond tar's end marker
    is necessary: otherwise a producer writing padding can block in wait().
    """
    directory = Path(directory).resolve()
    installed = directory / name
    if installed.is_symlink() or (cached and not installed.is_dir()):
        raise SystemExit(f'Unsafe cached installation root: {installed}')
    seen, expected_paths, content_hashes = set(), set(), {}
    count, total_bytes = 0, 0
    with tarfile.open(fileobj=stream, mode='r|') as tf:
        for member in tf:
            relative = Path(member.name)
            parts = relative.parts
            if not parts or parts[0] != name or relative.is_absolute() or '..' in parts:
                raise SystemExit(f'Unsafe archive member: {member.name}')
            if relative in seen:
                raise SystemExit(f'Duplicate archive member: {member.name}')
            seen.add(relative)
            expected_paths.add(relative)
            expected_paths.update(p for p in relative.parents if p != Path('.'))
            dest = directory / relative
            # A replaced ancestor must not redirect a cached-file check outside
            # the validated tree. Symbolic link entries themselves are checked
            # against their literal archive targets below.
            if dest != installed and not dest.parent.resolve().is_relative_to(installed):
                raise SystemExit(f'Escaping cached archive path: {member.name}')
            if member.issym() or member.islnk():
                base = relative.parent if member.issym() else Path('.')
                target = (directory / base / member.linkname).resolve()
                if Path(member.linkname).is_absolute() or not target.is_relative_to(installed):
                    raise SystemExit(f'Escaping archive link: {member.name}')
            if not (member.isfile() or member.isdir() or member.issym() or member.islnk()):
                raise SystemExit(f'Unsupported archive member: {member.name}')
            if cached:
                if member.isfile():
                    if dest.is_symlink() or not dest.is_file():
                        raise SystemExit(f'Missing or replaced cached tool file: {dest}')
                    with tf.extractfile(member) as archived:
                        expected = hashlib.file_digest(archived, 'sha256').hexdigest()
                    if digest(dest) != expected:
                        raise SystemExit(f'Cached Lean tool differs from release archive: {dest}')
                    content_hashes[relative] = expected
                elif member.islnk():
                    # Hard links carry no data. Reuse the hash of the already
                    # validated archive target, never an unchecked disk target.
                    target_name = Path(member.linkname)
                    expected = content_hashes.get(target_name)
                    if expected is None:
                        raise SystemExit(f'Unresolved archive hard link: {member.name}')
                    if dest.is_symlink() or not dest.is_file() or digest(dest) != expected:
                        raise SystemExit(f'Cached Lean hard link differs from release archive: {dest}')
                    content_hashes[relative] = expected
                elif member.issym():
                    if not dest.is_symlink() or os.readlink(dest) != member.linkname:
                        raise SystemExit(f'Cached Lean link differs from release archive: {dest}')
                elif dest.is_symlink() or not dest.is_dir():
                    raise SystemExit(f'Cached Lean directory differs from release archive: {dest}')
            else:
                tf.extract(member, directory, filter='data')
            count += 1
            total_bytes += member.size
            if progress and count % 1000 == 0:
                progress(count, total_bytes)
    if cached:
        actual = {p.relative_to(directory) for p in installed.rglob('*')} | {Path(name)}
        extra = actual - expected_paths
        if extra:
            raise SystemExit(f'Unexpected files in cached Lean installation: {sorted(map(str, extra))[:5]}')
    # Tar stops at its end marker before the decompressor has necessarily
    # drained its final output buffer. Never wait while that pipe remains full.
    while stream.read(1024 * 1024):
        pass
    if progress:
        progress(count, total_bytes)


def unpack_lean_archive(archive, directory, name, zstd):
    installed = directory / name
    cached = installed.exists() or installed.is_symlink()
    print(f'{"Validating cached" if cached else "Extracting"} Lean distribution: {installed}', flush=True)
    # A fresh installation becomes visible only after full decompression and
    # validation. Failed/interrupting extraction cannot poison a later retry.
    with tempfile.TemporaryDirectory(prefix=name + '-staging-', dir=directory) as staging:
        destination = directory if cached else Path(staging)
        proc = subprocess.Popen([zstd, '--decompress', '--stdout', str(archive)], stdout=subprocess.PIPE)
        try:
            process_tar_stream(proc.stdout, destination, name, cached,
                               lambda count, size: print(f'  Checked {count} entries ({size // (1024**2)} MiB)', flush=True))
            if proc.wait() != 0:
                raise SystemExit('zstd failed while extracting Lean')
            if not cached:
                if installed.exists() or installed.is_symlink():
                    raise SystemExit(f'Installation appeared while extracting; refusing to replace it: {installed}')
                (destination / name).rename(installed)
        finally:
            proc.stdout.close()
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()
    return installed


def install_lean(directory):
    target = {
        ('Darwin', 'arm64'): 'darwin_aarch64',
        ('Darwin', 'x86_64'): 'darwin',
        ('Linux', 'aarch64'): 'linux_aarch64',
        ('Linux', 'x86_64'): 'linux',
    }.get((platform.system(), platform.machine()))
    if target is None:
        raise SystemExit('No pinned Lean distribution for this host')
    name = f'lean-4.34.0-{target}'
    lock = json.loads((HERE / 'lean-distributions.lock.json').read_text())
    spec = lock['assets'][name + '.tar.zst']
    archive = directory / (name + '.tar.zst')
    if not archive.exists():
        part = archive.with_suffix('.download')
        run(['curl', '--fail', '--location', '--proto', '=https', '--tlsv1.2',
             '--retry', '3', '--output', part, spec['url']])
        if digest(part) != spec['sha256']:
            raise SystemExit(f'Checksum mismatch: {part}')
        part.rename(archive)
    print(f'Checking Lean archive SHA-256: {archive}', flush=True)
    if digest(archive) != spec['sha256']:
        raise SystemExit(f'Checksum mismatch: {archive}')
    # Python's streaming reader handles tar without retaining a multi-GB
    # uncompressed archive. Validate names and links before extracting.
    zstd = shutil.which('zstd')
    if zstd is None:
        raise SystemExit('Install/provide zstd on PATH to unpack the verified Lean archive')
    installed = unpack_lean_archive(archive, directory, name, zstd)
    run([installed / 'bin/lean', '--version'])
    return installed


def main():
    if sys.version_info < (3, 12):
        raise SystemExit('Bootstrap requires Python 3.12 or newer (safe tar extraction filters)')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--directory', type=Path, default=ROOT / '.tools/crypto-reuse')
    parser.add_argument('--lean-bin', type=Path, help='use an existing pinned Lean installation')
    parser.add_argument('--skip-comparator-build', action='store_true')
    args = parser.parse_args()
    directory = args.directory.resolve()
    directory.mkdir(parents=True, exist_ok=True)
    if shutil.disk_usage(directory).free < 5 * 1024**3:
        raise SystemExit('Need at least 5 GiB free before bootstrapping; proof builds need additional space')
    lock = json.loads((HERE / 'upstream.lock.json').read_text())
    lean_bin = args.lean_bin.resolve() if args.lean_bin else install_lean(directory) / 'bin'
    env = dict(os.environ, PATH=str(lean_bin) + os.pathsep + os.environ.get('PATH', ''),
               LAKE_NO_CACHE='true', LAKE_ARTIFACT_CACHE='false',
               LAKE_CACHE_DIR=str(directory / 'lake-cache'), LEAN_NUM_THREADS='2')
    # Public dependencies use SSH URLs upstream. Rewrite only for child Git
    # commands; no credentials or global configuration are needed.
    count = int(env.get('GIT_CONFIG_COUNT', '0'))
    env.update({'GIT_CONFIG_COUNT': str(count + 1),
                f'GIT_CONFIG_KEY_{count}': 'url.https://github.com/.insteadOf',
                f'GIT_CONFIG_VALUE_{count}': 'git@github.com:'})
    paths = {key: directory / key for key in lock['repositories']}
    for key, spec in lock['repositories'].items():
        checkout(spec, paths[key], env)
    for suite in ['', *lock['suites']]:
        for key in ['x86', 'x86proofs']:
            link_directory(paths['upstream'] / suite / '.lake/packages' / key, paths[key])
    link_directory(paths['comparator'] / '.lake/packages/lean4export', paths['lean4export'])
    # Lake compares configured Git origins. Keep its upstream spelling locally;
    # the process-only rewrite above still uses HTTPS for any actual fetch.
    for key in ['x86', 'x86proofs']:
        remote = lock['repositories'][key]['url'].replace('https://github.com/', 'git@github.com:') + '.git'
        run(['git', '-C', paths[key], 'remote', 'set-url', 'origin', remote], env=env)
    if not args.skip_comparator_build:
        run(['lake', '--no-cache', 'build', 'lean4export', 'comparator'], cwd=paths['comparator'], env=env)
    record = {'scope': 'tool-bootstrap-only', 'upstream': str(paths['upstream']),
              'comparator': str(paths['comparator']), 'lean_bin': str(lean_bin),
              'lock_sha256': digest(HERE / 'upstream.lock.json')}
    (directory / 'bootstrap.json').write_text(json.dumps(record, indent=2) + '\n')
    print(json.dumps(record, indent=2))
    print('Bootstrap is not proof evidence. Run check.py to replay the selected proof suite.')


if __name__ == '__main__':
    main()
