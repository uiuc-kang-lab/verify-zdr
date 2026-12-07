#!/usr/bin/env python3
"""Run the production client and service across a Unix relay that ends a receipt prefix."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PUBLIC_MODEL = 'assurance/evidence/encrypted-model-linux-2026-11-28.json'
DUPLEX = 'proof/duplex-application-response/evidence.json'
AUTHORITY = 'tee/nitro/tests/session.rs'
PARENTS = {
    PUBLIC_MODEL:'b3a8522e46e81f7f3e98b26be130cbe0905061cbea3d3db2dc7f96bc915f31c2',
    DUPLEX:'8052fd3fd2b0220f0528ba232f84d5d2c22f0b79efb301946cd574d2fceee6d2',
}
SOURCE_DIRS = ('src','tee/src','tee/nitro/src','tee/producer/src','tee/boundary/src',
               'tee/vendor/snow/src','tee/vendor/aws-nitro-enclaves-nsm-api/src')
MANIFESTS = ('Cargo.toml','tee/Cargo.toml','tee/Cargo.lock','tee/nitro/Cargo.toml',
             'tee/producer/Cargo.toml','tee/boundary/Cargo.toml','tee/vendor/snow/Cargo.toml',
             'tee/vendor/aws-nitro-enclaves-nsm-api/Cargo.toml')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return sha256(data).hexdigest()


def file_hash(path):
    return digest(path.read_bytes())


def fingerprint(directory, pattern):
    table = {str(f.relative_to(ROOT)):file_hash(f) for f in (ROOT/directory).rglob(pattern) if f.is_file()}
    require(table,'empty source fingerprint '+directory)
    data=json.dumps(table,sort_keys=True,separators=(',',':')).encode()
    return {'files':len(table),'sha256':digest(data)}


def prepare():
    receipts={}
    for name,h in PARENTS.items():
        require(file_hash(ROOT/name)==h,'changed parent '+name)
        receipts[name]=json.loads((ROOT/name).read_bytes())
    public=receipts[PUBLIC_MODEL]
    require(public['test_source']==AUTHORITY and file_hash(ROOT/AUTHORITY)==public['test_source_sha256'],
            'different development Authority source')
    test=(ROOT/AUTHORITY).read_text()
    begin='#[derive(Clone)]\nstruct Authority('
    end='\nfn roundtrip('
    require(test.count(begin)==1 and test.count(end)==1,'ambiguous test Authority')
    authority=test[test.index(begin):test.index(end)]
    require('Ok(b"private-test-registry".to_vec())' in authority,'different fixture evidence')
    return public,authority


def build(work, target, authority):
    command=['cargo','build','--manifest-path',str(ROOT/'tee/Cargo.toml'),'--release','--lib','-p','confined-nitro',
             '--no-default-features','--features','service,snow/use-getrandom,confined-boundary/client-io',
             '--locked','--offline','--jobs','2','--target-dir',str(target),'--message-format=json']
    result=subprocess.run(command,check=True,stdout=subprocess.PIPE,text=True)
    names={'confined_nitro','confined_tee','snow','sha2','serde_json'}
    libraries={}
    deps=set()
    for line in result.stdout.splitlines():
        event=json.loads(line)
        if event.get('reason')!='compiler-artifact':
            continue
        name=event['target']['name']
        for f in map(Path,event['filenames']):
            if f.suffix in ('.rlib','.so'):
                deps.add(f.parent)
            if name in names and f.suffix=='.rlib':
                require(name not in libraries,'ambiguous compiled '+name)
                libraries[name]=f
    require(set(libraries)==names,'missing selected production libraries')
    source=work/'receipt_probe.rs'
    source.write_text(authority+'\n'+(HERE/'relay.rs').read_text())
    binary=work/'receipt-probe'
    flags=['rustc','--edition=2021','--crate-name','receipt_interruption_probe','-C','opt-level=3',
           '-C','panic=abort',str(source),'-o',str(binary)]
    for name,f in sorted(libraries.items()):
        flags.extend(['--extern',name+'='+str(f)])
    for d in sorted(deps):
        flags.extend(['-L','dependency='+str(d)])
    subprocess.run(flags,check=True)
    return binary


def run(binary, name, arguments):
    child=subprocess.run([binary,name,*arguments],check=True,stdout=subprocess.PIPE,text=True,
                         timeout=5400)
    return [json.loads(line) for line in child.stdout.splitlines()]


def check_row(row,cut,actual_model):
    require(type(row['forwarded_receipt_bytes']) is int and row['forwarded_receipt_bytes']==cut,
            'different prefix')
    require(row['handler']==('checked model producer' if actual_model else 'fixed public callback'),
            'different computation')
    require(row['client_answer']=='2 + 2 = 4.' and row['client_receipt_flushed'] is True and
            row['client_return_before_receipt_forward'] is True and row['client_buffered_receipt_bytes']==36,
            'client did not return complete before receipt delivery')
    lengths=row['frame_payload_bytes']
    require(lengths==[32,197,48,48,47,36,32],'unexpected seven-frame sequence')
    to_server=sum(4+lengths[i] for i in (0,2,4))
    to_client=sum(4+lengths[i] for i in (1,3,5))
    require(row['client_sent_bytes']==to_server+36 and row['service_received_bytes']==to_server+cut
            and row['service_receipt_bytes_read']==cut and row['client_received_bytes']==to_client==row['service_sent_bytes'],
            'inconsistent duplex receipt accounting')
    require(row['service_returned_success'] is (cut==36) and row['service_eof_reads']==int(cut<36),
            'inconsistent service EOF or return status')


def verify_series(rows,cuts,model):
    require(len(rows)==len(cuts),'incomplete series')
    for row,cut in zip(rows,cuts):
        check_row(row,cut,model)


def controls(row):
    result=[]
    for name,changes,error in (
        ('service succeeded after partial forwarding',{'service_returned_success':True},'inconsistent service EOF'),
        ('client required peer acceptance',{'client_return_before_receipt_forward':False},'client did not return'),
        ('charge buffered rather than delivered bytes',{'service_receipt_bytes_read':36},'inconsistent duplex'),
        ('discard observed service EOF',{'service_eof_reads':0},'inconsistent service EOF'),
    ):
        try:
            check_row({**row,**changes},17,True)
        except ValueError as failure:
            require(str(failure).startswith(error),'unrelated control rejection')
        else:
            raise ValueError('accepted false result '+name)
        result.append(name)
    return result


def checked(weights,target):
    require(platform.system()=='Linux' and platform.machine()=='x86_64','expected x86_64 Linux local fixture')
    public,authority=prepare()
    require(weights.is_file() and weights.stat().st_size==public['packed_weights']['bytes'],'missing packed public checkpoint')
    # The compiled fixture authenticates the actual bytes consumed by every model run.
    with tempfile.TemporaryDirectory(prefix='receipt-interruption-') as directory:
        work=Path(directory)
        binary=build(work,target if target else work/'target',authority)
        quick=run(binary,'callback',[])
        verify_series(quick,range(37),False)
        model=run(binary,'model',[weights])
        verify_series(model,(0,17,36),True)
    inputs=[ROOT/p for p in (*MANIFESTS,AUTHORITY)]+[HERE/'relay.rs',Path(__file__).resolve(),HERE/'README.md']
    return {'schema':1,'parents_sha256':PARENTS,'inputs_sha256':{str(p.relative_to(ROOT)):file_hash(p) for p in inputs},
            'source_trees':{p:fingerprint(p,'*.rs') for p in SOURCE_DIRS},
            'compiled_tokenizer_tables':fingerprint('models/tokenizer','*.bin'),
            'rustc':subprocess.check_output(['rustc','--version'],text=True).strip(),
            'platform':'x86_64-linux','model':public['packed_weights'],'authority':public['attestation'],
            'fixed_callback':{'cuts_checked':list(range(37)),'successful_service_cuts':[36],
                              'all_clients_returned_public_answer':True},
            'model_runs':model,'rejected_report_controls':controls(model[1]),
            'scope':'Local seven-frame sessions use the selected source APIs, a development authority, '
                    'real Snow and ordinary Unix sockets. The selected ARM ELF and a live Nitro release '
                    'are separate qualifications. Counts describe these runs.'}


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('weights',type=Path)
    cli.add_argument('--target-dir',type=Path,help='optional reusable Cargo target, preferably on a RAM filesystem')
    args=cli.parse_args()
    print(json.dumps(checked(args.weights.resolve(),args.target_dir.resolve() if args.target_dir else None),
                     indent=2,sort_keys=True))
