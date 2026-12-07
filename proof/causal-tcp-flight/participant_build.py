"""Build the checked interactive simulator participant from the selected generated-flight sources."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
GEN = 'proof/generated-responder-commit/evidence.json'
FEEDBACK = 'proof/feedback-responder-reader/evidence.json'
PINS = {GEN: 'fe81874fc1f5cb8bcc3b3a901a6d06a5052ecd8690551c345ba184963e885f7e',
        FEEDBACK: '12d6dc7d0243bad97026bdd183711aabcd1e180378e3e3ecf57e69d8ff1e378a'}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def load(name, path):
    sys.path.insert(0, str(path.parent))
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def run(cmd, where, env=None, success=True):
    p = subprocess.run(cmd, cwd=where, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if success:
        require(p.returncode == 0, p.stdout[-6500:])
    return p


def stage(root, work, verus):
    for path, expected in PINS.items():
        require(digest(root / path) == expected, 'different selected receipt: ' + path)
    gen, feedback = (json.loads((root / path).read_bytes()) for path in (GEN, FEEDBACK))
    for path, expected in gen['inputs_sha256'].items():
        require(digest(root / path) == expected, 'changed generated-flight source: ' + path)
    for name, expected in feedback['tools_sha256'].items():
        require(digest(verus.parent / name) == expected, 'changed verifier tool: ' + name)
    upstream = load('build_actual_generator', (root/GEN).with_name('gen_stage.py'))
    width = load('previous_feedback_stage', (root/FEEDBACK).with_name('stage_feedback.py'))
    require(digest((root/FEEDBACK).with_name('stage_feedback.py')) ==
            feedback['inputs_sha256']['proof/feedback-responder-reader/stage_feedback.py'], 'feedback staging changed')
    base = work / 'parent'
    base.mkdir(exist_ok=True)
    entry, _ = upstream.stage(root, base, verus)
    modules = ('composition', 'handshake', 'freshness', 'noise_encoding', 'noise_nk', 'offer')
    for name in [*(m+'.rs' for m in modules), 'observer.rs', 'this_generate.rs']:
        require(digest(entry.with_name(name)) == gen['staged_sha256'][name], 'changed original stage: ' + name)
    width.typed(entry)
    require(digest(entry.with_name('this_generate.rs')) == feedback['staged_sha256']['this_generate.rs'],
            'different generated Flight width lemma')
    for name in [*(m+'.rs' for m in modules), 'this_generate.rs']:
        shutil.copyfile(entry.with_name(name), work/name)
    observer = entry.with_name('observer.rs').read_text()
    route = upstream.between(observer, '#[derive(Copy,Clone,PartialEq,Eq)]\npub struct Route', '// Both views')
    (work/'observer.rs').write_text('use vstd::prelude::*;\nverus! {\n'+route+'}\n')
    shutil.copyfile(HERE/'participant.rs', work/'participant.rs')
    small = work/'participant_lib.rs'
    small.write_text('use vstd::prelude::*;\n' + ''.join(f'pub mod {m};\n' for m in (*modules,'observer'))
                     + 'include!("this_generate.rs");\ninclude!("participant.rs");\n')
    return small


def controls(entry, args):
    file = entry.with_name('participant.rs')
    original = file.read_text()
    changes = {
        'accept_wrong_frame_header': ('read_word(first, 0) != 48', 'read_word(first, 0) != 47', 'accept'),
        'lose_committed_position': ('self.flight.consume(count);', 'self.flight.consume(0);', 'take'),
        'ignore_observed_stop': ('if self.stopped { return Chunk::Stopped; }',
                                 'if self.stopped && demand == 0 { return Chunk::Stopped; }', 'take'),
        'cancel_does_not_latch': ('self.stopped = true;', 'self.stopped = false;', 'stop'),
    }
    rejected = {}
    try:
        for name, (old, new, function) in changes.items():
            require(original.count(old) == 1, 'changed semantic mutation: '+name)
            file.write_text(original.replace(old, new))
            # --no-cheating requires full verification. Run the entire compact crate and
            # check that the failed postcondition is inside the targeted definition.
            start = original[:original.index('pub fn '+function+'(' if function != 'accept' else 'pub fn accept<')].count('\n') + 1
            tail = original.splitlines()[start:]
            end = start + next((i for i,line in enumerate(tail,1) if line.startswith('    pub fn ') or
                                line.startswith('impl Stream')), len(tail))
            p = run([*args,entry],entry.parent,success=False)
            locations = [int(n) for n in re.findall(r'participant\.rs:(\d+):\d+', p.stdout)]
            require(p.returncode != 0 and 'postcondition not satisfied' in p.stdout
                    and locations and all(start <= n <= end for n in locations)
                    and re.search(r'verification results:: .* [1-9][0-9]* errors?', p.stdout),
                    name+' did not fail a verified postcondition: '+p.stdout[-2000:])
            rejected[name] = 'causal_participant::'+function
    finally:
        file.write_text(original)
    return rejected


def build(*, root, work, verus):
    root, work, verus = (Path(x).resolve() for x in (root,work,verus))
    work.mkdir(exist_ok=True, parents=True)
    entry = stage(root,work,verus)
    args = [verus,'--crate-name','confined_boundary','--crate-type','lib','--edition','2021','--num-threads','1',
            '--rlimit','60','--triggers-mode','silent','--no-cheating','--out-dir',work]
    good = run([*args,'--compile',entry],work).stdout
    match = re.search(r'^verification results:: (\d+) verified, 0 errors$', good, re.M)
    require(match and 'partial verification' not in good, good)
    rejected = controls(entry,args)
    case = work/'participant'
    case.mkdir(exist_ok=True)
    helpers = load('flight_runtime_adapters', (root/GEN).with_name('samples.py'))
    shutil.copyfile(root/'tee/src/memory.rs', case/'memory.rs')
    (case/'noise.rs').write_text(helpers.metadata_adapter((root/'tee/src/noise.rs').read_text()))
    shutil.copyfile(HERE/'participant_main.rs', case/'main.rs')
    snow = json.dumps(str(root/'tee/vendor/snow'))
    (case/'Cargo.toml').write_text(f"""
[package]
name = "causal-flight-participant"
version = "0.1.0"
edition = "2021"
[[bin]]
name = "participant"
path = "main.rs"
[dependencies]
snow = {{ path = {snow}, default-features = false, features = ["default-resolver","use-chacha20poly1305","use-curve25519","use-sha2"] }}
zeroize = "=1.8.2"
""")
    lock = root/'tee/Cargo.lock'
    shutil.copyfile(lock, case/'Cargo.lock')
    env = {**os.environ,'CARGO_TARGET_DIR':str(work/'target'),'CARGO_BUILD_JOBS':'1','CARGO_INCREMENTAL':'0'}
    run(['cargo','metadata','--offline','--format-version=1'],case,env)
    got = helpers.registry(case/'Cargo.lock')
    require(got and got <= helpers.registry(lock), 'unexpected runtime dependency')
    run(['cargo','rustc','--release','--offline','--locked','-j1','--','-L',f'dependency={verus.parent}',
         '--extern',f'vstd={verus.parent}/libvstd.rlib','-L',f'dependency={work}',
         '--extern',f'confined_boundary={work}/libconfined_boundary.rlib'],case,env)
    exe = work/'target/release/participant'
    vectors = load('causal_first_protocol_vectors', HERE/'participant_vectors.py')
    return exe, {'strict_join':int(match[1]),'parents_sha256':PINS,'semantic_controls':rejected,
                 'protocol_vectors':vectors.check(exe,root),
                 'inputs_sha256':{name:digest(HERE/name) for name in
                                  ('participant.rs','participant_main.rs','participant_build.py','participant_vectors.py')},
                 'staged_sources_sha256':{p.name:digest(p) for p in sorted(work.glob('*.rs'))},
                 'production_adapter_sha256':digest(root/'tee/src/noise.rs')}


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    for key in ('root','work','verus'):
        cli.add_argument('--'+key,type=Path,required=True)
    exe, result = build(**vars(cli.parse_args()))
    print(json.dumps({'executable':str(exe),**result}, sort_keys=True))
