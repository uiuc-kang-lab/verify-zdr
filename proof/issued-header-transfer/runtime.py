"""Run the returned-prefix driver on the original issued Snow service fixture."""
import hashlib
import json
import shutil
import subprocess
from stage import CAUSAL, HERE, module


def run(command, cwd):
    p=subprocess.run(list(map(str,command)),cwd=cwd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if p.returncode:
        raise ValueError(p.stdout[-5000:])
    return p.stdout


def exercise(root,work,library,v):
    work.mkdir()
    parent=(root/CAUSAL).parent
    samples=module('issuer_metadata',root/'proof/generated-responder-commit/samples.py')
    (work/'noise.rs').write_text(samples.metadata_adapter((root/'tee/src/noise.rs').read_text()))
    shutil.copyfile(root/'tee/src/memory.rs',work/'memory.rs')
    service=(root/'proof/transparent-issued-service/vectors.rs').read_text().split('const NONCE:')[0]
    issuer=(root/'proof/fresh-issuer-responder/vectors.rs').read_text()
    audit=issuer[issuer.index('struct Audit;'):issuer.index('struct Flight(')]
    narrow=issuer[issuer.index('struct Restricted{'):issuer.index('#[derive(Clone)]\nstruct Wire')]
    service=service.replace('// AUDIT_AND_RESTRICTED_ISSUER',audit+'type Log=Rc<RefCell<Vec<(u8,usize,u8)>>>;\n'+narrow)
    template=(parent/'vectors.rs').read_text()
    common=template.split('#[derive(Clone,Copy,PartialEq)]')[0].replace('// BASE_TRANSPORT_AND_RESTRICTED_ISSUER',service)
    prepare=template[template.index('    let owner=19;'):template.index('    {let mut b=bus.borrow_mut();b.short_header')]
    anchor='    let mut io=client_io;'
    if prepare.count(anchor)!=1:
        raise ValueError('changed source fixture I/O')
    prepare=prepare.replace(anchor,'''    let trace=Rc::new(RefCell::new(Vec::new()));
    let mut watcher=Watch(trace.clone());
    let mut io=Checked::new(Tap{pipe:client_io,plan:plan.iter().copied().collect(),trace:trace.clone(),barrier});''')
    old='let h=match header::begin(ready,&edge,&io){Began::Started(h)=>h,_=>panic!("missing edge")};'
    if prepare.count(old)!=1:
        raise ValueError('changed authenticated-header constructor')
    prepare=prepare.replace(old,'let opened=transfer::from_edge(ready,&edge,io,watcher);')
    (work/'main.rs').write_text(common+(HERE/'vectors.rs').read_text().replace('// PREPARE_AUTHENTICATED_TICKET',prepare))
    snow=json.dumps(str(root/'tee/vendor/snow'))
    (work/'Cargo.toml').write_text(f'''[package]
name="issued-header-vectors"
version="0.1.0"
edition="2021"
[[bin]]
name="issued-header-vectors"
path="main.rs"
[dependencies]
snow={{path={snow},default-features=false,features=["default-resolver","use-chacha20poly1305","use-curve25519","use-sha2"]}}
zeroize="=1.8.2"
''')
    shutil.copyfile(root/'tee/Cargo.lock',work/'Cargo.lock')
    run(['cargo','metadata','--offline','--format-version=1'],work)
    resolved=samples.registry(work/'Cargo.lock')
    if not resolved or not resolved<=samples.registry(root/'tee/Cargo.lock'):
        raise ValueError('different Snow dependency set')
    run(['cargo','rustc','--release','--locked','--offline','-j1','--','-L',f'dependency={v.parent}',
         '--extern',f'vstd={v.parent}/libvstd.rlib','-L',f'dependency={library.parent}',
         '--extern',f'confined_boundary={library}'],work)
    expected='35 private deliveries, 35 stops, 20 terminal returns, 2 in-call barriers'
    for _ in range(2):
        if run([work/'target/release/issued-header-vectors'],work).strip()!=expected:
            raise ValueError('changed returned-header fixture matrix')
    return {'summary':expected,'repeats':2,'platform':'public-unit-fixture','nitro_attestations':0,
            'resolved_registry_sha256':hashlib.sha256(json.dumps(sorted(resolved),separators=(',',':')).encode()).hexdigest()}
