"""Replay original public Snow submissions and exercise the stopped byte observer."""
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ALLOCATION='proof/public-allocation-header/evidence.json'
PINS={
    ALLOCATION:'173c1022064d036987e2ee10614b260aff51fc30392e617b722a12bcc4f1dd6f',
    'proof/issued-header-transfer/evidence.json':'5269699926d0ab1701cea0b04713cb5612076e6d03a5aa1f0235c1899ed4005c',
    'proof/causal-issued-application/evidence.json':'b2c37a4a170fe15cf1b5a3e447f6532cc3d3c42b81d22cc797e7391622f43234',
    'proof/transparent-issued-service/evidence.json':'aa2e299163954983ccd8f500c0807e94f8b43a250b10f53b4ae94eebc62fd623',
}

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    m=importlib.util.module_from_spec(spec)
    sys.modules[name]=m
    spec.loader.exec_module(m)
    return m


def command(argv,cwd):
    proc=subprocess.run(list(map(str,argv)),cwd=cwd,text=True,capture_output=True)
    if proc.returncode:
        raise ValueError((proc.stdout+proc.stderr)[-5500:])
    return proc.stdout


def exercise(root,work,verus,library):
    """Compile once and replay twice. Keep parent imports in their own process."""
    return json.loads(command([sys.executable,'-B',HERE/'runtime.py',root,work,verus,library],root))


def worker(root,work,verus,library):
    work.mkdir(parents=True,exist_ok=True)
    inputs={}
    for rel,digest in PINS.items():
        if sha(root/rel)!=digest:
            raise ValueError('different frozen parent '+rel)
        inputs.update(json.loads((root/rel).read_bytes())['inputs_sha256'])
    parent=json.loads((root/ALLOCATION).read_bytes())
    prefix=root/'proof/public-allocation-header'
    used=['proof/public-allocation-header/'+p for p in ['stage.py','runtime.py','vectors.rs']]
    used+=['proof/'+p+'/vectors.rs' for p in ('causal-issued-application','transparent-issued-service',
                                             'fresh-issuer-responder','issued-header-transfer')]
    used+=['proof/generated-responder-commit/samples.py','tee/Cargo.lock','tee/src/noise.rs','tee/src/memory.rs']
    for rel in used:
        if sha(root/rel)!=inputs[rel]:
            raise ValueError('changed public fixture input '+rel)
    for tool,pin in parent['tools_sha256'].items():
        if sha(verus.parent/tool)!=pin:
            raise ValueError('changed fixture verifier '+tool)
    if sha(Path(command(['rustup','which','rustc'],root).strip()))!=parent['rustc_sha256']:
        raise ValueError('changed fixture Rust compiler')
    s=load('stage',prefix/'stage.py')
    r=load('allocation_runtime',prefix/'runtime.py')
    unit=work/'parent';unit.mkdir()
    entry=s.stage(root,unit,verus)
    staged={p.name:sha(p) for p in entry.parent.glob('*.rs')}
    if staged!=parent['staged_sha256']:
        raise ValueError('different parent executable crate')
    # The unchanged parent's strict proof is in the pinned receipt. This build
    # produces only the erased support library for the ordinary runtime cases.
    command([verus,'--crate-name','confined_boundary','--crate-type','lib','--num-threads','1',
             '--no-verify','--compile',entry],unit)
    crate=work/'fixture';crate.mkdir()
    original=r.fixture_source(root)
    main='\nfn main() {'
    if original.count(main)!=1 or original.count('fn run(bits:u16,k:usize,short:usize,action:Test)->Vec<u8>')!=1:
        raise ValueError('changed #576 fixture entry')
    head=original[:original.index(main)]
    (crate/'main.rs').write_text(head+'\n'+(HERE/'vectors.rs').read_text())
    samples=load('fixture_metadata',root/'proof/generated-responder-commit/samples.py')
    (crate/'noise.rs').write_text(samples.metadata_adapter((root/'tee/src/noise.rs').read_text()))
    shutil.copyfile(root/'tee/src/memory.rs',crate/'memory.rs')
    (crate/'Cargo.toml').write_text(f'''[package]
name="repeated-header-vectors"
version="0.1.0"
edition="2021"
[[bin]]
name="repeated-header-vectors"
path="main.rs"
[dependencies]
snow={{path={json.dumps(str(root/'tee/vendor/snow'))},default-features=false,features=["default-resolver","use-chacha20poly1305","use-curve25519","use-sha2"]}}
zeroize="=1.8.2"
''')
    shutil.copyfile(root/'tee/Cargo.lock',crate/'Cargo.lock')
    command(['cargo','metadata','--offline','--format-version=1'],crate)
    resolved=samples.registry(crate/'Cargo.lock')
    pin=hashlib.sha256(json.dumps(sorted(resolved),separators=(',',':')).encode()).hexdigest()
    if not resolved or not resolved<=samples.registry(root/'tee/Cargo.lock') or pin!=parent['ordinary']['resolved_registry_sha256']:
        raise ValueError('different Snow resolution')
    command(['cargo','rustc','--locked','--offline','--release','-j1','--','-L',f'dependency={verus.parent}',
             '--extern',f'vstd={verus.parent}/libvstd.rlib','-L',f'dependency={unit}',
             '--extern',f'confined_boundary={unit}/libconfined_boundary.rlib','-L',f'dependency={library.parent}',
             '--extern',f'deadlines={library}'],crate)
    exe=crate/'target/release/repeated-header-vectors'
    out=command([exe],crate)
    if command([exe],crate)!=out:
        raise ValueError('different repeated public execution')
    trees={};honest={}
    for line in out.splitlines():
        kind,*fields=line.split()
        if kind=='tree':
            q,m,policy,*counts=fields
            if len(counts)!=5 or (q,m) not in [('3','3'),('4','3')]:
                raise ValueError('different repeated tree result')
            trees.setdefault(q+'/'+m,{})[policy]=dict(zip(('wins','first_escape','escaped_wins','stopped','inside_existing_escape'),
                                                            map(int,counts)))
        elif kind=='honest':
            k,bits,length,digest=fields
            if len(digest)!=64 or set(digest)-set('0123456789abcdef'):
                raise ValueError('invalid returned-word hash')
            honest[k+'/'+bits]={'bytes':int(length),'sha256':digest}
        else:
            raise ValueError('unexpected fixture row')
    expected = {
        '3/3':{'honest':[8,0,0,0,0],'shared':[1,0,0,0,0],
               'revealing':[3,4,3,0,2],'stopping':[0,0,0,4,0]},
        '4/3':{'honest':[16,0,0,0,0],'shared':[5,0,0,0,0],
               'revealing':[8,8,7,0,4],'stopping':[1,0,0,8,0]},
    }
    values = {q:{name:list(row.values()) for name,row in cases.items()} for q,cases in trees.items()}
    if values!=expected:
        raise ValueError('wrong adaptive tree count or first-escape denominator')
    if set(honest)!={'3/0','3/256','4/0','4/1'} or set(trees)!= {'3/3','4/3'}:
        raise ValueError('incomplete test trees or authentic words')
    return {'platform':'public-unit-fixture','nitro_attestations':0,'repeats':2,
            'ordinary_completed_words':honest,'ordinary_deliveries':4,'ordinary_stopped_before_bind':2,
            'stream_controls':['first short mark retained','foreign generation mark ignored','oversized final word rejected'],
            'trees':trees,'resolved_registry_sha256':pin,'parent_staged_modules':len(staged),
            'original_fixture_prefix_sha256':hashlib.sha256(head.encode()).hexdigest(),
            'parent_source_sha256':{rel:inputs[rel] for rel in sorted(used)}}


if __name__=='__main__':
    print(json.dumps(worker(*(Path(x).resolve() for x in sys.argv[1:])),sort_keys=True))
