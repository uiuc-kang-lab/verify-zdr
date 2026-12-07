"""Compare the built static executables and local legacy inputs with the archived identities."""
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def record(path):
    digest = hashlib.sha256()
    with path.open('rb') as source:
        for chunk in iter(lambda: source.read(1024*1024), b''):
            digest.update(chunk)
    return {'bytes':path.stat().st_size,'sha256':digest.hexdigest()}


def check(reference_dir, candidate_dir):
    catalog = ROOT/'assurance/evidence/reference-release-profiles.json'
    selection = json.loads(catalog.read_bytes())['qualification']['profiles']['original']
    build = json.loads((HERE/'evidence.json').read_bytes())
    smoke = json.loads((HERE/'smoke.json').read_bytes())
    baseline = {}
    binaries = {}
    for role, path in [('client','nitro-client'),('service','image/service'),('model','image/model.bf16')]:
        baseline[role] = record(reference_dir / path)
        if baseline[role] != selection[role]:
            raise ValueError('different archived ' + role)
        if role in ['client','service']:
            candidate = record(candidate_dir/('nitro-'+role))
            if candidate != build['artifacts']['nitro-'+role] or candidate == baseline[role]:
                raise ValueError('unexpected candidate identity for ' + role)
            binaries[role] = candidate
    if binaries['client']['sha256'] != smoke['client_sha256']:
        raise ValueError('emulation used another client')
    return {'reference_profile':'original','reference_catalog_sha256':record(catalog)['sha256'],
            'development_inputs':baseline,'unsigned_candidate':binaries,
            'production_qualified':False}


if __name__=='__main__':
    print(json.dumps(check(Path(sys.argv[1]),Path(sys.argv[2])),sort_keys=True,indent=2))
