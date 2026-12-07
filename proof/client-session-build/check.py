#!/usr/bin/env python3
"""Cross-build and compare the pinned, ordinary and proof-staged ARM64 client."""
import argparse
import io
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tarfile
import tempfile

from mir import digest, get_functions
from native import compare_images, sha

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REV = '984584d05b04b3012ecb52ed03c71751a395fee9'
ELF = '4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38'
ARTICLE = ROOT/'proof/attested-client-session'
PREDECESSOR = '56e248d91a24da4afd07a21d0522f7d3a3672d44babc4bfb23f06abc335a36a6'
TARGET = 'aarch64-unknown-linux-musl'
SOURCES = ('tee/nitro/src/bin/client.rs', 'tee/nitro/src/protocol.rs', 'tee/nitro/src/verify.rs',
           'tee/nitro/src/config.rs', 'tee/nitro/aws-root.der', 'tee/src/channel.rs', 'tee/src/noise.rs',
           'tee/vendor/snow/src/resolvers/mod.rs', 'tee/Cargo.lock', 'tee/Cargo.toml',
           'tee/nitro/Cargo.toml', 'tee/boundary/Cargo.toml')


def run(command, cwd, env=None):
    p = subprocess.run(command, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if p.returncode:
        raise ValueError('command failed: ' + ' '.join(map(str, command)) + '\n' + p.stderr.decode()[-4000:])
    return p


def copy_dir(source, dest):
    if dest.exists():
        shutil.rmtree(dest)
    # Fresh mtimes ensure Cargo invalidates local crate units on every switch.
    shutil.copytree(source, dest, copy_function=shutil.copyfile)


def setup(work, args):
    release = work/'release'
    release.mkdir()
    snapshot = run(['git', 'archive', REV, 'tee', 'src', 'examples', 'Cargo.toml', 'Cargo.lock'], ROOT).stdout
    with tarfile.open(fileobj=io.BytesIO(snapshot)) as tar:
        tar.extractall(release, filter='data')
    (release/'.tools').symlink_to(ROOT/'.tools')
    raw = (ARTICLE/'evidence.json').read_bytes()
    if sha(raw) != PREDECESSOR:
        raise ValueError('changed session proof receipt')
    stage_work = work/'staging'
    stage_work.mkdir()
    stage = runpy.run_path(str(ARTICLE/'check.py'))['stage'](stage_work).parent
    expected = json.loads(raw)['staged_boundary_sha256']
    if {str(p.relative_to(stage)):sha(p.read_bytes()) for p in stage.rglob('*.rs')} != expected:
        raise ValueError('staged Rust differs from the authenticated session article')
    pin = work/'original-boundary'
    copy_dir(release/'tee/boundary/src', pin)
    sources = {}
    for rel in SOURCES:
        old = (release/rel).read_bytes()
        if old != (ROOT/rel).read_bytes():
            raise ValueError('ordinary file differs from pinned revision: ' + rel)
        sources[rel] = sha(old)
    # Confirm every file in the production client crates outside the changed
    # boundary Rust directory, including dependency sources, Cargo manifests,
    # build scripts and checked-in root material.
    for rel in ('tee/nitro/src', 'tee/src', 'tee/vendor'):
        paths = lambda base: {p.relative_to(base) for p in base.rglob('*') if p.is_file()}
        current, old = ROOT/rel, release/rel
        if paths(current) != paths(old) or any((current/p).read_bytes() != (old/p).read_bytes() for p in paths(old)):
            raise ValueError('ordinary sources differ in ' + rel)
    sysroot = args.sysroot.resolve(strict=True)
    clang = Path(shutil.which(args.clang) or args.clang).resolve(strict=True)
    tools = work/'compiler'
    tools.mkdir()
    include = tools/'kernel-include'
    include.mkdir()
    for key, loc in [('asm', '/usr/include/aarch64-linux-gnu/asm'),
                     ('asm-generic', '/usr/include/asm-generic'), ('linux', '/usr/include/linux')]:
        (include/key).symlink_to(Path(loc).resolve(strict=True))
    wrapper = tools/'arm64-cc'
    wrapper.write_text('#!/bin/sh\nexec "$ZDR_CC" --target=aarch64-unknown-linux-musl --sysroot="$ZDR_SYSROOT" '
                       '-isystem "$ZDR_SYSROOT/usr/include/aarch64-linux-musl" -isystem "$ZDR_KERNEL_HEADERS" '
                       '"-ffile-prefix-map=$ZDR_BUILD_TOOLS=/build" "-ffile-prefix-map=$CARGO_TARGET_DIR=/build/target" "$@"\n')
    wrapper.chmod(0o700)
    target = work/'target'
    rust = Path(run(['rustc', '--print', 'sysroot'], work).stdout.decode().strip())
    linker = rust/'lib/rustlib/x86_64-unknown-linux-gnu/bin/rust-lld'
    env = dict(os.environ, CARGO_TARGET_DIR=str(target), CARGO_NET_OFFLINE='true', SOURCE_DATE_EPOCH='0',
               RUSTUP_TOOLCHAIN='1.100.0', ZDR_CC=str(clang), ZDR_SYSROOT=str(sysroot), ZDR_BUILD_TOOLS=str(tools),
               ZDR_KERNEL_HEADERS=str(include), CC_aarch64_unknown_linux_musl=str(wrapper),
               AR_aarch64_unknown_linux_musl='ar', RANLIB_aarch64_unknown_linux_musl='ranlib',
               CARGO_TARGET_AARCH64_UNKNOWN_LINUX_MUSL_LINKER=str(linker),
               CARGO_TARGET_AARCH64_UNKNOWN_LINUX_MUSL_RUSTFLAGS=(
                   f'--remap-path-prefix={release}=/src --remap-path-prefix={os.environ["CARGO_HOME"]}=/cargo '
                   f'--remap-path-prefix={target}=/target'))
    for key in ('OPENSSL_NO_VENDOR', 'RUSTFLAGS', 'CARGO_ENCODED_RUSTFLAGS', 'RUSTC_WRAPPER', 'RUSTC_WORKSPACE_WRAPPER'):
        env.pop(key, None)
    return release, {'pinned':pin, 'current':ROOT/'tee/boundary/src', 'staged':stage}, sources, env


def build_full(release, work, env, sources):
    target = Path(env['CARGO_TARGET_DIR'])
    build = ['cargo', 'build', '--manifest-path', 'tee/Cargo.toml', '--release', '--locked', '--offline',
             '--target', TARGET, '-p', 'confined-nitro', '--no-default-features', '--features', 'client',
             '--bin', 'nitro-client']
    bins = {}
    for key, source in sources.items():
        copy_dir(source, release/'tee/boundary/src')
        log = run(build, release, env).stderr
        for crate in ('confined-boundary', 'confined-tee', 'confined-nitro'):
            if ('Compiling '+crate+' v').encode() not in log:
                raise ValueError('expected a fresh '+crate+' build for '+key)
        out = work/(key+'.elf')
        shutil.copyfile(target/TARGET/'release/nitro-client', out)
        bins[key] = out
    return bins


def compare_erasure(work, env, release, sources):
    area = work/'mir'
    area.mkdir()
    (area/'boundary').mkdir()
    protocol = (release/'tee/nitro/src/protocol.rs').read_text()
    adapter = protocol[protocol.index('struct StreamIo'):protocol.index('struct ReceiptHash')]
    template = (HERE/'frames.rs').read_text()
    (area/'frames.rs').write_text(template.replace('// PRODUCTION_STREAM_IO', adapter))
    target = Path(env['CARGO_TARGET_DIR'])
    deps = sorted({p.parent for ext in ('*.rlib','*.so') for p in target.rglob(ext)})
    std, = (target/TARGET).rglob('libvstd-*.rlib')
    common = ['rustc','--crate-type','lib','--edition','2021','--target',TARGET,
              '-C','opt-level=3','-C','panic=abort','-Awarnings']
    for dep in deps:
        common.extend(['-L','dependency='+str(dep)])
    functions, objects = {}, {}
    for key, source in [*sources.items(), ('control', sources['staged'])]:
        src = area/'boundary/src'
        copy_dir(source, src)
        if key == 'control':
            path = src/'effects.rs'
            text = path.read_text()
            start, end = text.index('pub fn read_frame<'), text.index('pub fn write_frame<')
            fragment = text[start:end]
            before = 'return Err(Error::Io);'
            if fragment.count(before) != 2:
                raise ValueError('read failure control site differs')
            path.write_text(text[:start] + fragment.replace(before, 'return Err(Error::Protocol);', 1) + text[end:])
        out = area/key
        out.mkdir()
        rlib, mir, obj = out/'libconfined_boundary.rlib', out/'boundary.mir', out/'frames.o'
        run([*common,'--crate-name','confined_boundary','--cfg','feature="client-io"','--extern','vstd='+str(std),
             '-C','strip=debuginfo','--emit',f'link={rlib},mir={mir}','boundary/src/lib.rs'], area, env)
        run([*common,'--crate-name','client_frames','--extern','confined_boundary='+str(rlib),
             '--emit','obj='+str(obj),'frames.rs'], area, env)
        functions[key] = get_functions(mir.read_text())
        objects[key] = obj.read_bytes()
    original = functions['pinned']
    if len(original) != 24 or any(set(r) != set(original) for r in functions.values()):
        raise ValueError('selected MIR function inventory differs')
    changed = {k for k in original if original[k]!=functions['current'][k]}
    if (changed != {'effects::read_frame'} or functions['current'] != functions['staged']
            or objects['pinned'] != objects['current'] or objects['pinned'] != objects['staged']):
        raise ValueError('ordinary and proof-stage erasures disagree')
    if (functions['control']['effects::read_frame'] == functions['staged']['effects::read_frame']
            or objects['control'] == objects['staged']):
        raise ValueError('read error control failed to distinguish compiled behavior')
    return dict(common={k:digest(original[k]) for k in sorted(original.keys()-changed)},
                read_frame={k:digest(r['effects::read_frame']) for k,r in functions.items() if k!='control'},
                frame_object_sha256=sha(objects['pinned']), frame_object_bytes=len(objects['pinned']),
                frame_error_control='first read error category distinguishes MIR and native frame object')


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--client',type=Path,required=True, help='the independently retained original ARM64 client')
    ap.add_argument('--sysroot',type=Path,required=True, help='unpacked ARM64 musl development package')
    ap.add_argument('--clang',default='clang', help='recorded Debian clang 19')
    ap.add_argument('--build-hashes',type=Path,help='record path-dependent full ELF hashes for this replay')
    args=ap.parse_args()
    if sha(args.client.read_bytes())!=ELF:
        raise ValueError('different original ARM64 client')
    with tempfile.TemporaryDirectory(prefix='client-session-build-') as tmp:
        work=Path(tmp).resolve()
        release, inputs, sources, env=setup(work,args)
        compiler=run(['rustc','-Vv'],work,env).stdout.decode().strip()
        if 'commit-hash: 0ef1bc386059596dada8fb65b50425aab2ea637a' not in compiler:
            raise ValueError('changed Rust compiler')
        bins={'selected':args.client.resolve(),**build_full(release,work,env,inputs)}
        hashes={k:sha(p.read_bytes()) for k,p in bins.items()}
        if args.build_hashes:
            args.build_hashes.write_text(json.dumps(hashes,indent=2,sort_keys=True)+'\n')
        evidence = dict(schema=1, revision=REV, selected_client_sha256=ELF, session_proof_sha256=PREDECESSOR,
                        sources_sha256=sources, rustc=compiler, target=TARGET, erasure=compare_erasure(work,env,release,inputs),
                        native=compare_images(bins),
                        whole_elf_equal_to_selected={k:h==ELF for k,h in hashes.items() if k!='selected'},
                        checker_sha256={p:sha((HERE/p).read_bytes()) for p in ['check.py','frames.rs','mir.py','native.py']})
        print(json.dumps(evidence,indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
