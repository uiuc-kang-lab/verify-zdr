#!/usr/bin/env python3
"""Check the ARM64 serializer, source acceptance join and immutable AWS primitive replay."""
import argparse
import hashlib
from importlib.util import spec_from_file_location,module_from_spec
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile
import replay
import machine

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
PARENT=ROOT/'proof/offer-qualification'
spec=spec_from_file_location('parent_offer_proof',PARENT/'check.py')
parent=module_from_spec(spec);spec.loader.exec_module(parent)
sha=parent.sha
PINS={
    'proof/offer-qualification/evidence.json':'8d21edd7bbd64b7c72d54af027a9ff6da094be3918e22310fccf7601f53c87bb',
}
PINS.update({
    'proof/client-approval/evidence.json':'b1da23377b8a32395910fe41a0a59e75458107eebd4e329b76a74d7146b2b706',
    'proof/client-sha384/evidence-adapter.json':'69f0d4cca91b946f03ae6a15c271f6715ae19bea036fb3c870ed7140ec5d9b19',
    'proof/client-sha384/evidence-evp-edges.json':'be606977245ca229a1513728694e29cd8b074aff7c4d4d54a14f102cdce4b991',
    'proof/client-sha384/evidence-one-update.json':'37ce2ccfeb398a07f9e0561cdc549f0bbe9e9dcff2a74bc79d35e03942ed1869',
    'proof/client-p384/evidence.json':'5e80a11baabbb056bf52e6f70b2847af2efee412ff97b9c0c387655a2b86228b',
    'proof/client-p384/scalar-evidence.json':'5e0fc4f40c387180b7e57ac7c50372a0fcb6af558dc4be9a319ca5df1f6dc998',
})

def stage(work):
    for key,val in PINS.items():
        if sha(ROOT/key)!=val:raise ValueError('changed proof '+key)
    entry=parent.stage(work)
    base=json.loads((PARENT/'evidence.json').read_bytes())
    for rel,dig in base['staged_boundary_sha256'].items():
        if sha(entry.parent/rel)!=dig:raise ValueError('changed parent boundary '+rel)
    shutil.copyfile(HERE/'message.rs',entry.with_name('client_cose_signature.rs'))
    with entry.open('a') as stream:stream.write('\npub mod client_cose_signature;\n')
    return entry

def strict(work,verus,entry):
    expected=json.loads((PARENT/'evidence.json').read_bytes())['tools_sha256']
    if any(sha(verus.parent/k)!=v for k,v in expected.items()):raise ValueError('wrong Verus toolchain')
    return parent.strict([verus,'--num-threads','1','--rlimit','60','--no-cheating','--triggers-mode','silent',
                          '--crate-type','lib','--crate-name','confined_boundary',entry],work)

def source_controls(work,verus,entry):
    p=entry.with_name('client_cose_signature.rs')
    src=p.read_text()
    out={}
    for name,func,old,new in (
        ('drop payload octet','progress','copied(initial,source,(count-1) as nat).push(source[count-1])','copied(initial,source,(count-1) as nat).push(0u8)'),
        ('use noncanonical width','canonical','if n<24 {seq!','if n<25 {seq!'),
        ('attest another 48-byte digest','accepted_signature','a.primitives.signature_valid(key,P::sha384(message(e.protected@,e.payload@)),e.signature@),',
         'a.primitives.signature_valid(key,P::sha384(seq![0u8]),e.signature@),')):
        p.write_text(parent.once(src,old,new))
        try:rc,log=parent.capture([verus,'--num-threads','1','--rlimit','60','--triggers-mode','silent','--crate-type',
                'lib','--crate-name','confined_boundary','--verify-only-module','client_cose_signature','--verify-function','*'+func,entry],work,ok=False)
        finally:p.write_text(src)
        diag=re.search(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied)$',log,re.M)
        if not rc or not diag or p.name+':' not in log or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?',log,re.M) or re.search(r'error\[E|time.?out|rlimit|resource limit',log,re.I):
            raise ValueError('expected semantic rejection '+name+'\n'+log)
        out[name]=diag[1]
    return out

def machine_controls(image):
    # Change the claimed mathematical outcome in an isolated checker module. Never
    # modify or execute a different client, document, certificate, digest or signature.
    text=(HERE/'machine.py').read_text()
    out={}
    cases=[
        ('wrong length low octet','s.a.extract(7,0,n)','s.a.extract(7,0,n)&s.bv(127,8)','prefix',(256,16384)),
        ('narrow arbitrary source byte',"s.add('stored source octet',stores[0][1],value)","s.add('stored source octet',stores[0][1],value&s.bv(127,8))",'copy_step',(True,)),
        ('advance source twice',"s.word('x20'),body+i+s.bv(1)","s.word('x20'),body+i+s.bv(2)",'copy_step',(False,)),
        ('assume growth by one','expected=s.a.ite(s.a.bvugt(cap+cap,s.bv(8)),cap+cap,s.bv(8))','expected=cap+s.bv(1)','grow_capacity',()),
        ('return vector capacity as length','(16,n)):s.add(\'original descriptor output\'','(16,cap)):s.add(\'original descriptor output\'','returned',()),
        ('hash one fewer byte',"('x1',message),('x2',length),('x8',stack-s.bv(192))","('x1',message),('x2',length-s.bv(1)),('x8',stack-s.bv(192))",'forwarded',()),
        ('replace last digest byte with first','cell(s,slot(s,s.word(\'x3\'),i)),val','cell(s,slot(s,s.word(\'x3\'),i)),digest[0] if i==47 else val','forwarded',()),
        ('exchange original key and signature',"('x4',sig),('x5',96),('x30',0x3831ac)","('x4',key),('x5',96),('x30',0x3831ac)",'forwarded',()),
    ]
    for name,old,new,fn,args in cases:
        altered=parent.once(text,old,new)
        space={'__name__':'mutated_public_signature_proof','__file__':str(HERE/'machine.py')}
        exec(compile(altered,str(HERE/'machine.py'),'exec'),space)
        try:
            space[fn](image,*args)
        except machine.Counterexample as err:
            if 'witness mismatch' in str(err):diag='concrete public input contradicts the claim'
            elif 'solver status' in str(err):diag='satisfiable symbolic counterexample'
            else:raise
            out[name]=diag
        else:
            raise ValueError('incorrect native transfer property accepted: '+name)
    return out

def machine_evidence(target):
    image=target.read_bytes()
    if hashlib.sha256(image).hexdigest()!=replay.old.proof.CLIENT:raise ValueError('wrong selected client')
    return machine.obligations(image),machine_controls(image)

def report(v,count,source_neg,native,native_neg,data,clang,lld,qemu):
    import triton
    import cryptography
    from cryptography.hazmat.bindings import _rust
    import importlib.metadata
    if importlib.metadata.version('triton-library')!='1.0.0rc4':
        raise ValueError('use the pinned Triton distribution')
    original=json.loads((PARENT/'evidence.json').read_bytes())['archived_aws']
    approvals=json.loads((ROOT/'proof/client-approval/evidence.json').read_bytes())['checked_result']
    sha_adapter=json.loads((ROOT/'proof/client-sha384/evidence-adapter.json').read_bytes())
    p384=json.loads((ROOT/'proof/client-p384/evidence.json').read_bytes())
    if (data['document_sha256']!=original['document_sha256'] or data['document_sha256']!=sha_adapter['fixture_sha256']
        or data['embedded_trust_root_and_first_bundle_der_sha256']!=original['embedded_root_sha256']
        or data['embedded_trust_root_and_first_bundle_der_sha256']!=approvals['root_der_sha256']
        or data['original_sig_structure_bytes']!=sha_adapter['input_lengths']['cose']
        or any(x!=replay.old.proof.CLIENT for x in (approvals['client_sha256'],sha_adapter['elf_sha256'],p384['client_sha256']))):
        raise ValueError('unmatched ELF, original AWS input, embedded root or signing structure length')
    resolver=lambda p:Path(shutil.which(str(p))).resolve()
    files=[HERE/k for k in ('README.md','check.py','message.rs','machine.py','archive.S','replay.py')]
    files+= [PARENT/'check.py',ROOT/'proof/client-approval/layout.json',ROOT/'proof/client-approval/approval.py',
             ROOT/'proof/nsm-issuer/request-requirements.txt',ROOT/'proof/nsm-issuer/request_execution.py',
             ROOT/'proof/nsm-issuer/response_loops.py',ROOT/'proof/nsm-issuer/wire_vectors.py',
             ROOT/'proof/client-sha384/adapter_result.ml',ROOT/'proof/client-sha384/evp_edges.ml',
             ROOT/'proof/client-sha384/adapter_fixture.S',Path(replay.old.__file__),Path(replay.old.proof.__file__),
             Path(replay.old.check_vectors.__file__),Path(replay.old.build_linked_runner.__code__.co_filename),
             Path(replay.old.proof.integration.__file__),Path(replay.old.proof.native.__file__),
             Path(replay.old.proof.native.elf.__file__),Path(replay.old.proof.native.elf.machine.__file__),
             Path(replay.old.proof.native.elf.machine.pilot.__file__),
             replay.old.FIXTURE,replay.old.FIXTURE.with_name('provenance.json'),parent.DER,parent.NATIVE]
    tools={k:sha(v.parent/k) for k in ('verus','rust_verify','vstd.vir','z3')}
    tools.update({k:sha(resolver(p)) for k,p in [('clang',clang),('lld',lld),('qemu',qemu),('python',sys.executable)]})
    tools['cryptography_python_extension']=sha(Path(_rust.__file__).resolve())
    tools['triton']=sha(Path(triton.__file__).resolve())
    libs=Path(triton.__file__).resolve().with_name('triton_library.libs')
    for so in sorted(libs.iterdir()):
        if so.is_file():tools[so.name]=sha(so)
    return {'schema':1,'parents_sha256':PINS,'tools_sha256':tools,'triton_version':importlib.metadata.version('triton-library'),'cryptography_version':cryptography.__version__,
            'strict_source_boundary_and_join':count,'source_semantic_controls':source_neg,
            'pinned_linux_arm64_sha256':replay.old.proof.CLIENT,'dual_solver_obligations':native,
            'native_semantic_controls':native_neg,'single_process_immutable_aws':data,
            'inputs_sha256':{str(f.resolve().relative_to(ROOT)):sha(f) for f in files}}

def run(work,verus,target,clang,lld,qemu):
    engine=work/'proof';engine.mkdir()
    lib=stage(engine);count=strict(engine,verus,lib)
    source_neg=source_controls(engine,verus,lib)
    native,neg=machine_evidence(target)
    exe=work/'archive';exe.mkdir()
    sample=replay.native(target,exe,clang,lld,qemu)
    return report(verus,count,source_neg,native,neg,sample,clang,lld,qemu)

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__);cli.add_argument('client',type=Path)
    cli.add_argument('--verus',type=Path,default=os.getenv('ZDR_VERUS'))
    for tool in ('clang','lld','qemu'):cli.add_argument('--'+tool,required=True)
    args=cli.parse_args()
    if not args.verus:cli.error('source scripts/env.sh or pass --verus')
    with tempfile.TemporaryDirectory(prefix='client-cose-signature-') as w:
        record=run(Path(w),args.verus.resolve(),args.client.resolve(),args.clang,args.lld,args.qemu)
    print(json.dumps(record,indent=2,sort_keys=True))
