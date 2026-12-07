"""Single ordinary ARM64 call sequence on the unmodified public AWS sample."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
sys.path.insert(0,str(ROOT/'proof/client-sha384'))
# The archived helper imports proof/native-wipe/check.py by the short name
# 'check'. Keep it isolated when the caller has already imported its own checker.
existing_checker=sys.modules.pop('check',None)
try:
    import check_adapter_vectors as old
finally:
    if existing_checker is not None:
        sys.modules['check']=existing_checker
if Path(old.proof.native.__file__).resolve()!=ROOT/'proof/native-wipe/check.py':
    raise ValueError('wrong native ELF proof helper: '+str(old.proof.native.__file__))
from cryptography import x509
from cryptography.hazmat.primitives import serialization

def digest(data):
    return hashlib.sha256(data).hexdigest()

def native(target,work,clang,lld,qemu):
    data=target.read_bytes()
    if digest(data)!=old.proof.CLIENT:raise ValueError('wrong pinned ARM64 image')
    baseline=json.loads((ROOT/'proof/client-approval/layout.json').read_bytes())
    entries={'libc_start':old.entries(data)['libc_start']}
    for local,pc in (('cose_decode',0x523eec),('path_verify',0x389894),('signature_structure',0x5212ac),
                     ('hash384',0x38f7fc),('verify_signature',0x38f3ec)):
        (item,)=[val for val in baseline.values() if int(val['pc'],16)==pc]
        entries[local]=item
    # The pinned runner compares all mapped PT_LOAD bytes with the original ELF.
    start=(old.HERE/'adapter_fixture.S').read_text().split('run_case:\n',1)[0]
    document=old.FIXTURE.read_bytes()
    if digest(document)!=old.FIXTURE_HASH:raise ValueError('wrong AWS sample')
    root=(ROOT/'tee/nitro/aws-root.der').read_bytes()
    root_at=old.proof.native.elf._linked_data(data,0x22df13,533,4)
    if root!=root_at or root!=document[1583:2116]:
        raise ValueError('embedded trust root differs from first archived bundle certificate')
    (work/'aws.bin').write_bytes(document)
    runner=old.build_linked_runner(target,work,clang,lld,entries,start+(HERE/'archive.S').read_text(),old.proof.CLIENT)
    signed=old.signing_inputs()['cose']
    key=x509.load_der_x509_certificate(document[932:1570]).public_key().public_bytes(
        serialization.Encoding.X962,serialization.PublicFormat.UncompressedPoint)
    d=hashlib.sha384(signed).digest()
    expected=key+signed+d+document[4300:]
    outcomes={}
    for cpu in ('cortex-a53','max'):
        run=subprocess.run([qemu,'-cpu',cpu,'-U','OPENSSL_armcap',runner],capture_output=True,timeout=30)
        if run.returncode or run.stdout!=expected or run.stderr:
            raise ValueError(f'{cpu} native join disagrees: status {run.returncode}, public output {len(run.stdout)}, {run.stderr!r}')
        outcomes[cpu]=digest(run.stdout)
    return {'document_sha256':digest(document),'complete_public_output_sha256':outcomes,'original_sig_structure_bytes':len(signed),
            'sig_structure_sha256':digest(signed),'digest_passed_to_p384':d.hex(),
            'verified_leaf_point_sha256':digest(key),'verified_signature_sha256':digest(document[4300:]),
            'bundle_certificates_including_root':4,'separate_leaf_certificates':1,'total_der_certificates':5,
            'embedded_trust_root_and_first_bundle_der_sha256':digest(root),'path_verification_unix_seconds':1680004560,
            'linked_symbols':entries}

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__);cli.add_argument('client',type=Path)
    for name in ('clang','lld','qemu'):cli.add_argument('--'+name,required=True)
    args=cli.parse_args()
    with tempfile.TemporaryDirectory(prefix='native-cose-signature-') as work:
        print(json.dumps(native(args.client.resolve(),Path(work),args.clang,args.lld,args.qemu),indent=2,sort_keys=True))
