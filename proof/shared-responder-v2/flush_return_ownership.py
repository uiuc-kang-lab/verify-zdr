"""Compile lifetime and move probes inside the real native flush-return module."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib


PROBES = (
    ('retain_scoped_flush_return', "fn keep<'a>(t: FlushReturn<'a>) -> FlushReturn<'a> { t }", None),
    ('rebrand_scoped_flush_return',
     "fn change<'a: 'b, 'b>(t: FlushReturn<'a>) -> FlushReturn<'b> { t }",
     'lifetime may not live long enough'),
    ('reuse_scoped_flush_return',
     "fn twice<'a>(t: FlushReturn<'a>) -> (FlushReturn<'a>, FlushReturn<'a>) { (t, t) }",
     'use of moved value'),
)


def native_libraries(release, imports, directory):
    # The pinned Cargo stores dependencies in package output directories.
    # Also accept its flat layout when the caller provides that release directory.
    candidates = set((release / 'deps').glob('lib*'))
    candidates.update((release / 'build').glob('*/*/out/lib*'))
    paths = {name: set() for name in imports}
    for source in sorted(candidates):
        if source.suffix not in ('.rlib', '.so', '.dylib'):
            continue
        link = directory / source.name
        if not link.exists():
            link.symlink_to(source)
        name = source.name[3:].split('-')[0]
        if name in paths and source.suffix == '.rlib':
            paths[name].add(link)
    result = {}
    for name, files in paths.items():
        if len(files) != 1:
            raise ValueError(f'expected one packaged {name} library in {release}, found {sorted(files)}')
        result[name] = files.pop()
    return result


def ownership_controls(work, entries, rustc, *, release=None):
    """Use normal Cargo rlibs and the final native application sources from this graph."""
    cargo = work / 'cargo'
    release = Path(release or (cargo / 'target' / 'release')).resolve()
    crate = 'owned_application'
    entry, _ = entries[crate]
    manifest = tomllib.loads((cargo / crate / 'Cargo.toml').read_text())
    if (cargo / crate / manifest['lib']['path']).resolve() != entry.resolve():
        raise ValueError('the staged application differs from the native Cargo package')
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        directory = Path(tmp)
        libraries = directory / 'deps'
        libraries.mkdir()
        paths = native_libraries(release, manifest['dependencies'], libraries)
        source = directory / 'src'
        shutil.copytree(entry.parent, source)
        writer = source / 'returned_socket_write.rs'
        probe = source / 'flush_ownership_probe.rs'
        with writer.open('a') as f:
            f.write(f'\ninclude!("{probe.name}");\n')
        cmd = [rustc, '--edition=2021', '--crate-type=lib', '--crate-name', crate, '-A', 'warnings',
               '--emit=metadata', '--error-format=json', '-L', f'dependency={libraries}', '--out-dir', directory]
        for name, path in sorted(paths.items()):
            cmd.extend(['--extern', f'{name}={path}'])
        for label, body, expected in PROBES:
            probe.write_text(body + '\n')
            run = subprocess.run([*cmd, source / entry.name], cwd=directory, capture_output=True, text=True, timeout=180)
            if expected is None:
                if run.returncode:
                    raise ValueError(f'ordinary same-run ownership failed for {label}\n{run.stderr}')
                continue
            errors = [msg for line in run.stderr.splitlines()
                      if (msg := json.loads(line)).get('level') == 'error' and msg.get('spans')]
            if not run.returncode or not errors or any(expected not in msg['message'] or not any(
                    span['is_primary'] and Path(span['file_name']).name == probe.name for span in msg['spans']
                    ) for msg in errors):
                raise ValueError(f'unexpected compiler result for {label}\n{run.stderr}')
    return sorted(title for title, _, expected in PROBES if expected)
