"""Qualify the actual stopped endpoints and their public packet tester."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
PAIR=HERE.parent/'padded-stopped-pair'
PROJECT=HERE.parent/'padded-prefix-projection'
spec=importlib.util.spec_from_file_location('qualified_pair',PAIR/'check.py')
parent=importlib.util.module_from_spec(spec)
spec.loader.exec_module(parent)

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def qualify(exports,work):
    pair=PAIR/'evidence.json'
    project=PROJECT/'evidence.json'
    for file,h in json.loads(pair.read_bytes())['inputs_sha256'].items():
        if sha(ROOT/file)!=h: raise ValueError(file)
    op=HERE.parent/'padded-packet-submission'
    stock=HERE.parent/'padded-stock-operands'
    for receipt,field in [(project,'inputs_sha256'),(op/'evidence.json','source_sha256'),(stock/'evidence.json','inputs_sha256')]:
        for f,h in json.loads(receipt.read_bytes())[field].items():
            if sha(ROOT/f)!=h: raise ValueError(f)
    # Reproduce the canonical predecessor including its controls. Its staged
    # endpoint modules then remain in work for the combined strict build.
    if parent.qualify(exports,work)!=json.loads(pair.read_bytes()):
        raise ValueError('different stopped pair')
    lib=work/'src/lib.rs'
    for name,path in [('tester',HERE/'tester.rs'),('projection',PROJECT/'projection.rs'),('operands',op/'submission.rs'),('challenge',HERE/'challenge.rs')]:
        shutil.copyfile(path,lib.with_name(name+'.rs'))
        with lib.open('a') as out: out.write('pub mod '+name+';\n')
    stockmod=lib.parent/'operands'
    stockmod.mkdir()
    shutil.copyfile(stock/'stock.rs',stockmod/'stock.rs')
    with lib.with_name('operands.rs').open('a') as out: out.write('\npub mod stock;\n')
    deps=[HERE/'check.py',HERE/'tester.rs',pair,project,PROJECT/'projection.rs',op/'evidence.json',stock/'evidence.json',HERE/'challenge.rs',ROOT/'tee/boundary/src/packet_game.rs',
          ROOT/'tee/boundary/src/receipt_channel_hybrid.rs',ROOT/'tee/boundary/src/finite_oracle.rs']
    source_pins={str(p.relative_to(ROOT)):sha(p) for p in deps}
    tool=Path(os.environ['ZDR_VERUS'])
    def run(opts):
        return subprocess.run([tool,'--crate-type','rlib','--crate-name','padded_prefix_tester','--num-threads','1',
            '--triggers-mode','silent','--import',f'confined_boundary={exports}/confined_boundary.vir',
            '--extern',f'confined_boundary={exports}/libconfined_boundary.rlib','--out-dir',work,*opts,lib],cwd=work,
            stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=240)
    strict=run(['--no-cheating','--compile'])
    passed=re.search(r'^verification results:: (\d+) verified, 0 errors$',strict.stdout,re.M)
    if strict.returncode or not passed: raise RuntimeError(strict.stdout[-5000:])
    changes=[('read_raw_ciphertext_without_frame','clients','let frame=packet::Export::Record{ciphertext:c}.observed::<D>();','let frame=c;'),
             ('suppress_the_packet_vote','marginal','|r:Record<A>|observe(r.label,r.side,r.cap,projected::<A,D>(r,policy))','|r:Record<A>|false'),
             ('drop_missing_packet_mass','marginal','packets(d.drop_last()).push((d.last().0.record,d.last().1))',
              'if d.last().0.record.cipher.is_none(){packets(d.drop_last())}else{packets(d.drop_last()).push((d.last().0.record,d.last().1))}')]
    article=lib.with_name('tester.rs')
    original=article.read_text()
    for label,fn,a,b in changes:
        if original.count(a)!=1: raise ValueError(label)
        article.write_text(original.replace(a,b))
        err=run(['--verify-only-module','tester','--verify-function',fn])
        if err.returncode!=1 or not re.search(r'^error: (postcondition not satisfied|assertion failed)',err.stdout,re.M):
            raise ValueError(label+'\n'+err.stdout[-3500:])
    article=lib.with_name('challenge.rs')
    original=article.read_text()
    a='if real_arm || use_original {ch.seal_once(&original,cipher)}else{ch.seal_once(&alternate,cipher)}'
    if original.count(a)!=1: raise ValueError('ambiguous challenge selection')
    article.write_text(original.replace(a,'ch.seal_once(&original,cipher)'))
    err=run(['--verify-only-module','challenge','--verify-function','seal'])
    if err.returncode!=1 or not re.search(r'^error: (postcondition not satisfied|assertion failed)',err.stdout,re.M):
        raise ValueError('wrong challenge arm\n'+err.stdout[-3500:])
    if any(sha(ROOT/f)!=v for f,v in source_pins.items()): raise ValueError('sources changed')
    return {'strict_verified':int(passed[1]),'rejected_changes':[k[0] for k in changes]+['seal_original_in_alternate_arm'],'inputs_sha256':source_pins}
if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('exports',type=Path)
    with tempfile.TemporaryDirectory() as scratch:
        print(json.dumps(qualify(cli.parse_args().exports.resolve(),Path(scratch)),indent=2,sort_keys=True))
