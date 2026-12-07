"""Check signed-hex policy conversion against the native selected release consumer."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FROZEN = HERE.parent / 'offer-qualification'
spec = importlib.util.spec_from_file_location('same_call_offer', FROZEN / 'check.py')
same = importlib.util.module_from_spec(spec)
spec.loader.exec_module(same)
capture, strict, sha, once = same.capture, same.strict, same.sha, same.once
CONFIG = ROOT / 'tee/nitro/src/config.rs'
CHANNEL = ROOT / 'tee/src/channel.rs'
POLICY = ROOT / 'tee/src/policy.rs'
FROZEN_HASH = '8d21edd7bbd64b7c72d54af027a9ff6da094be3918e22310fccf7601f53c87bb'


def block(source, start, stop):
    return source[source.index(start):source.index(stop, source.index(start))]


def compact(source):
    return ''.join(source.split())


def project(code):
    config = CONFIG.read_text()
    # Keep the original field names, sequence of PCRs and guards. Lower the
    # iterator's zero comparison to the verified existential nonzero scan.
    selection = block(config, '        let pcrs = [', '        Ok(Policy {')
    guard = 'if pcrs.iter().any(|p| *p == [0; 48])'
    selection = once(selection, guard, 'if !live(fields.pcr0,&pcrs[0]) || !live(fields.pcr1,&pcrs[1]) || !live(fields.pcr2,&pcrs[2])')
    selection = selection.replace('&self.', 'fields.')
    selection = once(selection, 'return Err("debug/empty measurement");', 'return None;')
    code = once(code, '    // CLIENT_POLICY_FIELDS', selection)

    manifest = block(config, '        if self.version !=', '\n    }\n}')
    manifest = manifest.replace('self.', 'fields.')
    manifest = once(manifest, 'return Err("unsupported manifest");', 'return None;')
    manifest = once(manifest, 'Ok(DeploymentIdentity {', 'let deployment=[')
    for name in ['executable', 'model', 'tokenizer']:
        manifest = once(manifest, name + ': hex(&fields.' + name + '_sha256)?,', 'hex::<32>(fields.' + name + ')?,')
    manifest = once(manifest, 'configuration: CHANNEL.digest(),', 'hash.hash256(&preimage::configuration(16392,61440)),')
    manifest = once(manifest, '})', '];')
    code = once(code, '    // MANIFEST_FIELDS', manifest)
    originals = [
        (config, 'if s.len() != N * 2 || !s.is_ascii() { return Err("invalid digest"); }'),
        (config, 'let mut out = [0; N]; for (i, b) in out.iter_mut().enumerate() { *b = u8::from_str_radix(&s[2 * i..2 * i + 2], 16).map_err(|_| "invalid digest")?; } Ok(out)'),
        (config, 'Ok(Policy { platform: PLATFORM.into(), measurement: measurement(&pcrs), deployment: self.manifest.identity()?, })'),
        (config, 'Sha256::digest(confined_boundary::attestation_acceptance::measurement_preimage(pcrs)).to_vec()'),
        (CHANNEL.read_text(), 'Sha256::digest(preimage::configuration(self.max_request_bytes,self.max_response_bytes,)).into()'),
        (POLICY.read_text(), 'Sha256::digest(confined_boundary::preimage::deployment(&[self.executable,self.model,self.tokenizer,self.configuration,])).into()'),
    ]
    if not all(compact(s) in compact(original) for original,s in originals):
        raise ValueError('changed native policy primitive')
    return code


def stage(work):
    if sha(FROZEN/'evidence.json') != FROZEN_HASH:
        raise ValueError('changed same-call receipt')
    root = same.stage(work)
    expected = json.loads((FROZEN/'evidence.json').read_text())['staged_boundary_sha256']
    if any(sha(root.parent/path) != digest for path,digest in expected.items()):
        raise ValueError('changed same-call stage')
    (root.parent/'offer_policy_fields.rs').write_text(project((HERE/'fields.rs').read_text()))
    with root.open('a') as f:
        f.write('\npub mod offer_policy_fields;\n')
    return root


def native(work, root):
    host = work/'native'; host.mkdir()
    tee = host/'tee'; tee.mkdir()
    boundary = tee/'boundary'; boundary.mkdir()
    boundary_manifest = (ROOT/'tee/boundary/Cargo.toml').read_text()
    boundary_manifest = once(boundary_manifest,'../../.tools/verus-source/source/vstd',str(ROOT/'.tools/verus-source/source/vstd'))
    (boundary/'Cargo.toml').write_text(boundary_manifest+'\n[lib]\npath='+json.dumps(str(root))+'\n')
    production = (ROOT/'tee/Cargo.toml').read_text()
    (tee/'Cargo.toml').write_text(production[:production.index('# Independent workspace')]+
        block(production,'[dependencies]','[dev-dependencies]')+'\n[lib]\npath='+json.dumps(str(ROOT/'tee/src/lib.rs'))+'\n')
    (host/'Cargo.toml').write_text('''[package]
name="offer-policy-fields"
version="0.1.0"
edition="2021"
[[bin]]
name="offer-policy-fields"
path="vectors.rs"
[dependencies]
confined-boundary={path="tee/boundary"}
confined-tee={path="tee"}
serde={version="1",features=["derive"]}
serde_json="1"
sha2="=0.10.9"
openssl="0.10"
[patch.crates-io]
snow={path='''+json.dumps(str(ROOT/'tee/vendor/snow'))+'}\n')
    modules = '\n'.join(f'#[path={json.dumps(str(path))}] mod {name};' for name,path in [('config',CONFIG),('selected_verifier',same.NATIVE)])
    (host/'vectors.rs').write_text(once((HERE/'vectors.rs').read_text(),'// ORIGINAL_MODULES',modules))
    shutil.copyfile(ROOT/'tee/Cargo.lock',host/'Cargo.lock')
    capture(['cargo','metadata','--offline','--format-version=1'],host)
    from check_flight_history import dependencies
    actual = dependencies(host/'Cargo.lock')
    if not actual or not actual <= dependencies(ROOT/'tee/Cargo.lock'):
        raise ValueError('changed native dependency selection')
    capture(['cargo','build','--locked','--offline','--release'],host)
    return json.loads(capture([host/'target/release/offer-policy-fields'],host)[1])


def controls(work, verus, root):
    changes = [
        ('reverse high and low nibble', 'hex','out[i]=16*high+low;', 'out[i]=16*low+high;'),
        ('upper-case range off by one', 'digit', "c-b'A'+10", "c-b'A'+9"),
        ('permit another manifest version', 'decode','fields.version != 1','fields.version != 2'),
        ('permit another model size', 'decode','fields.model_bytes != 1_192_099_840','fields.model_bytes != 1_192_099_841'),
        ('omit third PCR zero guard', 'decode',' || !live(fields.pcr2,&pcrs[2])',''),
        ('substitute model digest for tokenizer', 'decode','hex::<32>(fields.tokenizer)?,','hex::<32>(fields.model)?,'),
        ('reverse service request and response limits','decode','preimage::configuration(16392,61440)','preimage::configuration(61440,16392)'),
        ('measure PCRs in another order','decode','att::measurement_preimage(&pcrs)','att::measurement_preimage(&[pcrs[1],pcrs[0],pcrs[2]])'),
        ('bind authorization to an unrelated challenge','verify_fields','noise,raw_policy,challenge,raw_offer','noise,raw_policy,[0u8;32],raw_offer'),
    ]
    module = root.parent/'offer_policy_fields.rs'
    original = module.read_text()
    evidence = {}
    for name,func,before,after in changes:
        module.write_text(once(original,before,after))
        try:
            status,log = capture([verus,'--crate-type','lib','--crate-name','confined_boundary',
                '--triggers-mode','silent','--rlimit','30','--verify-only-module','offer_policy_fields',
                '--verify-function','*'+func,root],work,ok=False)
        finally:
            module.write_text(original)
        failures = sorted(set(re.findall(r'^error: (postcondition not satisfied|assertion failed|invariant not satisfied at end of loop body)$',log,re.M)))
        if not status or not failures or module.name+':' not in log or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?',log,re.M) or re.search(r'rlimit|time.?out|resource limit|error\[E',log,re.I):
            raise ValueError('missing semantic failure for '+name+'\n'+log)
        evidence[name] = failures
    return evidence


def run(work,verus):
    root = stage(work)
    count = strict([verus,'--crate-type','lib','--crate-name','confined_boundary','--num-threads','4',
                    '--rlimit','60','--triggers-mode','silent','--no-cheating',root],work)
    results = controls(work,verus,root)
    runtime = native(work,root)
    files = [Path(__file__),HERE/'fields.rs',HERE/'vectors.rs',FROZEN/'check.py',FROZEN/'offer.rs',
             FROZEN/'evidence.json',CONFIG,CHANNEL,POLICY,same.HELPER,same.NATIVE,same.DER,ROOT/'tee/Cargo.lock',
             ROOT/'tee/Cargo.toml',ROOT/'tee/boundary/Cargo.toml',ROOT/'proof/noise-packets/check_flight_history.py',
             ROOT/'proof/noise-packets/check_executable_observer.py']
    return {
        'schema':1,'verified_boundary_fields_and_same_call':count,'semantic_controls':results,'native_policy_vectors':runtime,
        'inputs_sha256':{str(p.resolve().relative_to(ROOT)):sha(p) for p in files},
        'staged_boundary_sha256':{str(p.relative_to(root.parent)):sha(p) for p in sorted(root.parent.rglob('*.rs'))},
        'tools_sha256':{name:sha(verus.parent/name) for name in ['verus','rust_verify','vstd.vir','z3']},
        'scope':'Exact case-insensitive ASCII hex pairs, six decoded policy strings, configuration and deployment digests, and same-call witness. '
                'The raw policy to decoded fields relation and operator authentication remain separate. The runtime uses ordinary policy inputs only.'}


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    args=p.parse_args()
    if not args.verus:
        p.error('source scripts/env.sh or use --verus')
    with tempfile.TemporaryDirectory(prefix='offer-policy-fields-') as tmp:
        evidence=run(Path(tmp),args.verus.resolve())
    print(json.dumps(evidence,indent=2,sort_keys=True))
