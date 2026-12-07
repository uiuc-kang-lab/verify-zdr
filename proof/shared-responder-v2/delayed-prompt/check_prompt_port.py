"""Exercise the selected CLI prompt path using two live, independently enrolled local connections."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib

HERE = Path(__file__).resolve().parent
CLI = Path('tee/nitro/src/bin/client.rs')
PROTOCOL = Path('tee/nitro/src/protocol.rs')
PROMPT = Path('tee/boundary/src/prompt.rs')
CLIENT_REVISIONS = (
    '984584d05b04b3012ecb52ed03c71751a395fee9',
    'd05607ed2541478203fe204575af0cd585ffcc78',
)


def once(text, old, new):
    if text.count(old) != 1:
        raise ValueError('different selected client statement: ' + old)
    return text.replace(old, new)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def registry(path):
    return {(p['name'], p['version'], p['checksum']) for p in tomllib.loads(path.read_text())['package']
            if 'source' in p and p['source'].startswith('registry+')}


def prep(root, work):
    if any(work.iterdir()):
        raise ValueError('supply a fresh directory')
    for revision in CLIENT_REVISIONS:
        for path in (CLI, PROTOCOL, PROMPT):
            archived = subprocess.check_output(['git', 'show', f'{revision}:{path}'], cwd=root)
            if archived != (root / path).read_bytes():
                raise ValueError(f'{path} differs from client revision {revision}')
    cli = (root / CLI).read_text()
    helpers = cli[cli.index('struct PromptSource<R>'):cli.index('fn run()')]
    body = cli[cli.index('    let input = read_prompt(unbuffered'):cli.index('    Ok(())\n}', cli.index('    let input = read_prompt(unbuffered'))]
    body = once(body, 'unbuffered(&std::io::stdin())?', 'input')
    body = once(body, 'unbuffered(&std::io::stdout())', 'Ok(output)')
    handshake = 'let session = protocol::connect_nitro('
    if cli.count(handshake) != 1 or cli.index(handshake) >= cli.index('    let input = read_prompt(unbuffered'):
        raise ValueError('different selected authentication order')
    protocol = (root / PROTOCOL).read_text()
    if protocol.count('session,&[0;8],body') != 1:
        raise ValueError('different selected fixed request identifier')
    tests = (root / 'tee/nitro/tests/session.rs').read_text()
    authority = tests[tests.index('#[derive(Clone)]'):tests.index('fn roundtrip(')]
    data = (HERE / 'prompt_ports.rs.in').read_text()
    for old, value in (('/* selected prompt and stdout */', helpers),
                       ('/* selected post-connect caller */', body), ('/* local test attestation */', authority)):
        data = once(data, old, value)
    (work / 'main.rs').write_text(data)
    p = json.dumps
    (work / 'Cargo.toml').write_text(f'''[package]
name="late-private-prompt"
version="0.1.0"
edition="2021"
[[bin]]
name="late-private-prompt"
path="main.rs"
[dependencies]
confined-nitro={{path={p(str(root / "tee/nitro"))},default-features=false}}
confined-tee={{path={p(str(root / "tee"))}}}
confined-boundary={{path={p(str(root / "tee/boundary"))},features=["client-io"]}}
snow={{path={p(str(root / "tee/vendor/snow"))}, default-features=false, features=["default-resolver","use-getrandom","use-curve25519","use-sha2","use-chacha20poly1305"]}}
zeroize={{version="=1.8.2",features=["alloc"]}}
[patch.crates-io]
snow={{path={p(str(root / "tee/vendor/snow"))}}}
aws-nitro-enclaves-nsm-api={{path={p(str(root / "tee/vendor/aws-nitro-enclaves-nsm-api"))}}}
''')
    lock = root / 'tee/Cargo.lock'
    shutil.copyfile(lock, work / 'Cargo.lock')
    subprocess.run(['cargo', 'metadata', '--offline', '--format-version=1'], cwd=work, check=True, stdout=subprocess.DEVNULL)
    selected = registry(work / 'Cargo.lock')
    if not selected or not selected <= registry(lock):
        raise ValueError('different registry version or checksum')
    return len(selected), sha(data.encode())


def run(root, work):
    packages, code = prep(root, work)
    build = subprocess.check_output(
        ['cargo', 'build', '--release', '--quiet', '--offline', '--locked', '--message-format=json-render-diagnostics'],
        cwd=work, text=True,
    )
    events = (json.loads(line) for line in build.splitlines())
    binaries = [entry['executable'] for entry in events
                if entry.get('reason') == 'compiler-artifact'
                and entry.get('target', {}).get('name') == 'late-private-prompt' and entry.get('executable')]
    if len(binaries) != 1:
        raise ValueError('expected exactly one client fixture executable')
    binary = binaries[0]
    actual = subprocess.check_output([binary], cwd=work, timeout=90, text=True).splitlines()
    expected = (HERE / 'expected.txt').read_text().splitlines()
    if expected != actual:
        raise ValueError(f'different prompt coverage {actual!r}')
    sources = (CLI, PROTOCOL, PROMPT, Path('tee/nitro/tests/session.rs'), Path('tee/Cargo.lock'))
    return {
        'suites': actual,
        'registry_packages': packages,
        'client_revisions': CLIENT_REVISIONS,
        'fixture_sha256': code,
        'inputs_sha256': {str(path): sha((root / path).read_bytes()) for path in sources},
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=HERE.parents[2])
    parser.add_argument('--work', type=Path, help='retain the staged build in a new directory')
    args = parser.parse_args()
    if args.work:
        work = args.work.resolve()
        work.mkdir(parents=True)
        result = run(args.root.resolve(), work)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            result = run(args.root.resolve(), Path(tmp))
    print(json.dumps(result, indent=2, sort_keys=True))
