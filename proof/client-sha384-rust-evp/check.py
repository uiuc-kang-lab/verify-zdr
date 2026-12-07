#!/usr/bin/env python3
"""Check the linked one-message Rust/EVP path and execute the archived input on both ARM models."""
import argparse
import hashlib
import importlib.metadata
import json
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

import evp
import replay
import triton
from cryptography.hazmat.bindings import _rust

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
PARENTS={
    'proof/client-cose-signature/evidence.json':'9ed63a91859f261ac2909dbab3416c07b6a71b2e91be935c2f87758296321b31',
    'proof/client-sha384/evidence-one-update.json':'37ce2ccfeb398a07f9e0561cdc549f0bbe9e9dcff2a74bc79d35e03942ed1869',
    'proof/client-sha384/evidence-evp-branch.json':'a8fe6b69d9f4763b1971b24793bb16bebf866efb6b1e6e5506ca351afc8a9ddc',
    'proof/client-sha384/evidence-provider.json':'a27d1dc79367db6c5f466f8749f4717fa18b41fdd659ffa84c417231877238fd',
    'proof/client-sha384/evidence-evp-edges.json':'be606977245ca229a1513728694e29cd8b074aff7c4d4d54a14f102cdce4b991',
    'proof/client-sha384/evidence-adapter.json':'69f0d4cca91b946f03ae6a15c271f6715ae19bea036fb3c870ed7140ec5d9b19',
}

def sha(data):
    return hashlib.sha256(data).hexdigest()

def filesha(path):
    return sha(Path(path).read_bytes())

def parents():
    loaded={}
    for name,expected in PARENTS.items():
        data=(ROOT/name).read_bytes()
        if sha(data)!=expected:raise ValueError('different frozen receipt '+name)
        loaded[name]=json.loads(data)
    return loaded

def controls(image):
    # Change transfer properties in the checker while keeping the native image immutable.
    cases={
        'wrong_SHA384_NID':("regs([('x0',673)])","regs([('x0',672)])"),
        'wrong_provider_fetch_operation':("('x1',1),('x2',lookup_name)","('x1',2),('x2',lookup_name)"),
        'different_input_pointer':("('x0',alg),('x1',message)","('x0',alg),('x1',slot(s,message,1))"),
        'truncated_length_above_concrete_witness':("('x0',alg),('x1',message),('x2',length)","('x0',alg),('x1',message),('x2',length&s.bv(8191))"),
        'final_on_different_context':("0x160-0x30)),('x1',alg)","0x160-0x30)),('x1',evp)"),
        'final_workspace_overlaps_output':("s.a.bvuge(output,s.word('sp'))","s.a.bvult(output,s.word('sp'))"),
        'Rust_reports_47_bytes':("cell(s,slot(s,rust_out,72),8),48","cell(s,slot(s,rust_out,72),8),47"),
        'last_Nitro_octet_replaced_with_first':("cell(s,slot(s,dest,1+j)),d","cell(s,slot(s,dest,1+j)),digits[0] if j==47 else d"),
        'success_labeled_None':("cell(s,dest),1","cell(s,dest),0"),
    }
    path=HERE/'evp.py'
    source=path.read_text()
    out={}
    for name,(old,new) in cases.items():
        if source.count(old)!=1:raise ValueError('unstable control '+name)
        scope={'__file__':str(path),'__name__':'altered_evp'}
        exec(compile(source.replace(old,new),str(path),'exec'),scope)
        try:scope['run_path'](image,False)
        except evp.Counterexample as error:
            diagnostic=str(error)
            if 'witness mismatch' in diagnostic:out[name]='concrete witness contradicts mutated property'
            elif 'solver status' in diagnostic:out[name]='satisfiable symbolic counterexample'
            else:raise
        else:raise ValueError('invalid transfer claim accepted '+name)
    if out['truncated_length_above_concrete_witness']!='satisfiable symbolic counterexample':
        raise ValueError('required an SMT counterexample beyond the exemplar input')
    return out

def native(work,target,clang,lld,qemu,data):
    old=replay.old
    symbols=old.entries(target.read_bytes())
    entries={k:symbols[k] for k in ('rust_sha384','rust_hash','nitro_hash384','libc_start')}
    signing=old.signing_inputs()['cose']
    if sha(signing)!=data['sig_structure_sha256'] or len(signing)!=4309:
        raise ValueError('wrong archived signed bytes')
    (work/'message.bin').write_bytes(signing)
    prefix=(old.HERE/'adapter_fixture.S').read_text().split('run_case:\n',1)[0]
    runner=old.build_linked_runner(target,work,clang,lld,entries,prefix+(HERE/'archive.S').read_text(),old.proof.CLIENT)
    outcomes={}
    for n in (0,1,111,112,127,128,129,4309):
        digest=hashlib.sha384(signing[:n]).digest()
        expected=bytes(4)+digest+bytes(16)+struct.pack('<Q',48)+b'\x01'+digest
        reports={}
        for cpu in ('cortex-a53','max'):
            proc=subprocess.run([qemu,'-cpu',cpu,'-U','OPENSSL_armcap',runner],input=struct.pack('<I',n),capture_output=True,timeout=30)
            if proc.returncode or proc.stderr or proc.stdout!=expected:
                raise ValueError(f'public Rust/EVP replay on {cpu}/{n} differs; exit={proc.returncode}, got {proc.stdout.hex()}, stderr={proc.stderr!r}')
            reports[cpu]=sha(proc.stdout)
        outcomes[str(n)]={'rust_and_nitro_fields_sha256':reports,'sha384':digest.hex()}
    if outcomes['4309']['sha384']!=data['digest_passed_to_p384']:
        raise ValueError('joined full historical digest disagrees with caller evidence')
    return {'cases':outcomes,'canonical_signed_bytes':len(signing),'canonical_signed_bytes_sha256':sha(signing),
            'source_aws_document_sha256':filesha(old.FIXTURE),'entry_points':entries}

def run(work,target,clang,lld,qemu):
    old=replay.old
    records=parents()
    cone=records['proof/client-cose-signature/evidence.json']
    # Verify frozen solver and tool/runner inputs before using the transfer kernel and ELF wrapper.
    tool_paths={'python':Path(sys.executable).resolve(),'triton':Path(triton.__file__).resolve(),'cryptography_python_extension':Path(_rust.__file__).resolve()}
    for key,cmd in [('clang',clang),('lld',lld),('qemu',qemu)]:tool_paths[key]=Path(shutil.which(str(cmd))).resolve()
    libs=tool_paths['triton'].with_name('triton_library.libs')
    tool_paths.update({p.name:p for p in libs.iterdir() if p.is_file()})
    tools={k:filesha(p) for k,p in tool_paths.items()}
    if any(d!=cone['tools_sha256'][k] for k,d in tools.items()):raise ValueError('wrong toolchain')
    version=importlib.metadata.version('triton-library')
    if version!=cone['triton_version']:raise ValueError('wrong instruction semantics version')
    for rel,d in cone['inputs_sha256'].items():
        if filesha(ROOT/rel)!=d:raise ValueError('changed source-to-native parent input '+rel)
    numerics=records['proof/client-sha384/evidence-one-update.json']
    registration=records['proof/client-sha384/evidence-evp-branch.json']
    descriptor=registration['legacy_descriptor']
    if (int(descriptor['address'],16),descriptor['digest_nid'],descriptor['digest_bytes'])!=(evp.LEGACY,673,48):
        raise ValueError('different recorded legacy digest descriptor')
    for function_id in range(1,5):
        if evp.CALLBACKS[120+8*function_id]!=int(registration['provider_table'][str(function_id)],16):
            raise ValueError('lookup postcondition disagrees with the proved registration row')
    if (not numerics['shared_entry_return_contracts'] or not numerics['native_one_update_digest_proved']
            or evp.LIMIT>numerics['maximum_single_update_bytes']):
        raise ValueError('numeric one-message contracts do not cover this invocation')
    for parent in (numerics,registration):
        for rel,d in parent['proof_inputs'].items():
            if rel.endswith(('.ml','.patch')) and filesha(ROOT/rel)!=d:raise ValueError('changed theorem or decoding source '+rel)
    theorems={key:numerics['closed_theorem_sha256'][key] for key in (
        'CLIENT_SHA384_INIT_MESSAGE_CONTEXT','CLIENT_SHA384_UPDATE_ONE_MESSAGE','CLIENT_SHA384_FINAL_MESSAGE_DIGEST')}
    image=target.read_bytes()
    if sha(image)!=old.proof.CLIENT or any(records[name].get('elf_sha256',records[name].get('pinned_linux_arm64_sha256'))!=sha(image) for name in records):
        raise ValueError('different linked native image in parent layer')
    positives={key:evp.run_path(image,empty) for key,empty in [('nonempty',False),('empty',True)]}
    negatives=controls(image)
    sample=native(work,target,clang,lld,qemu,cone['single_process_immutable_aws'])
    return {'schema':1,'elf_sha256':sha(image),'parents_sha256':PARENTS,'tools_sha256':tools,'triton_version':version,
            'original_instructions_and_obligations':positives,'semantic_controls':negatives,'archive':sample,
            'closed_numerical_theorems_sha256':theorems,'registration_theorems_sha256':registration['closed_theorem_sha256'],
            'inputs_sha256':{str((HERE/k).relative_to(ROOT)):filesha(HERE/k) for k in ('README.md','evp.py','check.py','archive.S')}}

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('client',type=Path)
    for k in ('clang','lld','qemu'):parser.add_argument('--'+k,required=True)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='sha384-rust-evp-') as tmp:
        report=run(Path(tmp),args.client.resolve(),args.clang,args.lld,args.qemu)
    print(json.dumps(report,sort_keys=True,indent=2))
