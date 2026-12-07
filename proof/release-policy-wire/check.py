#!/usr/bin/env python3
"""Check the fixed normal-packager policy profile against the actual public packaging command."""
import argparse
import ast
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
DEPLOY=ROOT/'tee/nitro/deploy'
sys.path.insert(0,str(DEPLOY))
import package

SOURCE=HERE/'policy.rs'
VECTORS=HERE/'vectors.rs'
NAMES=('executable_sha256','model_sha256','tokenizer_sha256','pcr0','pcr1','pcr2')
RANGES=((62,126),(150,214),(242,306),(355,451),(465,561),(575,671))
TOOLS={'verus':'c2ba0b04a0195bb76c25e340f3bc3eb5691a268056a733965d2fdf107a89d4d0',
    'rust_verify':'4d22df9aa997a7b39990468ab66dbf2cc236a0dba87b1e7b3ca1bb11052296c2',
    'vstd.vir':'7891f549b26c095e49ec885d9941453c05d0bf26e495756fe7f7540a89faa56e',
    'z3':'e583c4186a45e72411fa2cb2048401eed03f0f8e5f24694676a8f6271a50b765'}
CASES=(
    ('reverse_nibbles','append_hex','out.push(hi);out.push(lo);','out.push(lo);out.push(hi);'),
    ('accept_uppercase_digit','ascii','if v<10{48+v}else{87+v}', 'if v<10{48+v}else{55+v}'),
    ('interchange_pcr_sources','field_bytes','else if i==3{&f.pcrs[0]}','else if i==3{&f.pcrs[1]}'),
    ('skip_version', 'literal', 'if i==0{b"{\\n  \\"manifest\\": {\\n    \\"version\\": 1,\\n    \\"executable_sha256\\": \\""}', 'if i==0{b"{\\n  \\"manifest\\": {\\n    \\"executable_sha256\\": \\""}'),
    ('change_model_size','literal','else if i==3{b"\\",\\n    \\"model_bytes\\": 1192099840\\n  },\\n  \\"pcr0\\": \\""}',
                                'else if i==3{b"\\",\\n    \\"model_bytes\\": 1192099841\\n  },\\n  \\"pcr0\\": \\""}'),
    ('drop_final_newline','encode','v.extend_from_slice(b"\\"\\n}\\n");v','v.extend_from_slice(b"\\"\\n}");v'),
    ('accept_suffix','recognizes','if raw.len()!=expected.len(){return false;}','if raw.len()!=expected.len(){return true;}'),
    ('ignore_raw_byte','recognizes','if raw[i]!=expected[i]{return false;}','if i>0 && raw[i]!=expected[i]{return false;}'),
    ('omit_last_pcr_byte','layout','else{671}\n}', 'else{670}\n}'),
    ('trust_length_for_identity','injective','requires wire(a)==wire(b),ensures a==b','requires wire(a).len()==wire(b).len(),ensures a==b'),
)

def digest(data):return sha256(data).hexdigest()
def sha(p):return digest(p.read_bytes())
def relative(path):return str(path.relative_to(ROOT))
def run(args,w,check=True):
    result=subprocess.run(args,cwd=w,capture_output=True,timeout=180)
    text=(result.stdout+result.stderr).decode(errors='replace')
    if check and result.returncode:raise ValueError('command failed\n'+text)
    return result.returncode,text

def packager_profile():
    # Match the normal preparation expression structurally and the deployment command that supplies it.
    tree=ast.parse((DEPLOY/'package.py').read_text())
    prep=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=='prepare')
    actual=next(n.value for n in prep.body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)
                and n.targets[0].id=='manifest')
    want=ast.parse("""dict(version=1, executable_sha256=digest(output / 'service'),
                          model_sha256=MODEL_HASH, tokenizer_sha256=tokenizer, model_bytes=MODEL_BYTES)""",mode='eval').body
    if ast.dump(actual)!=ast.dump(want) or package.MODEL_BYTES!=1192099840:raise ValueError('different prepare manifest')
    build=(DEPLOY/'build.sh').read_text()
    if 'python3 tee/nitro/deploy/package.py policy "$out/image/deployment.json" "$out/measurements.json" "$out/client-policy.json"' not in build:
        raise ValueError('different policy build inputs')
    return [x.arg for x in actual.keywords]

def fixtures(w,exe):
    def write(path,x):path.write_text(json.dumps(x)+'\n')
    def make_public(data,fields,manifest,values):
        write(w/'deployment.json',manifest)
        write(w/'measurements.json',{'Measurements':{'HashAlgorithm':'Sha384 { ... }',
            **{f'PCR{i}':v for i,v in enumerate(values)}}})
        package.policy(w/'deployment.json',w/'measurements.json',w/'client-policy.json')
        packed=(w/'client-policy.json').read_bytes()
        fields.write_bytes(data)
        produced=subprocess.check_output([exe,'encode',fields],timeout=15)
        return produced,packed
    def accepts(fields,docs):
        paths=[]
        for i,raw in enumerate(docs):
            path=w/f'case{i}';path.write_bytes(raw);paths.append(path)
        return subprocess.check_output([exe,'recognize',fields,*paths],text=True,timeout=15).splitlines()
    def manifest(d):return dict(version=1,executable_sha256=d[0].hex(),model_sha256=d[1].hex(),tokenizer_sha256=d[2].hex(),model_bytes=package.MODEL_BYTES)

    summary={}
    token=package.tokenizer_digest()
    for label,d in (
        ('normal_public_digests',(sha256(b'public service fixture').digest(),bytes.fromhex(package.MODEL_HASH),bytes.fromhex(token),
                                   *tuple(bytes(range(i,i+48)) for i in (1,64,128)))),
        ('all_hex_digits',(bytes(range(32)),bytes(range(32,64)),bytes(range(64,96)),
                         bytes(range(96,144)),bytes(range(144,192)),bytes(range(208,256)))),
        ('edge_bytes',(bytes(32),bytes([255])*32,bytes([15,240])*16,bytes([1])+bytes(47),
                      bytes(47)+bytes([1]),bytes([255])*48)),
    ):
        fields=w/'fields';mf=manifest(d);values=[v.hex().upper() for v in d[3:]]
        produced,packed=make_public(b''.join(d),fields,mf,values)
        if produced!=packed or len(packed)!=675 or accepts(fields,[packed])!=['true']:raise ValueError('incorrect native policy encoding')
        for v,(a,b) in zip(d,RANGES,strict=True):
            if packed[a:b]!=v.hex().encode():raise ValueError('different ASCII field positions')
        parsed=json.loads(packed);compact=package.gate.canonical(parsed)
        variants={'compact_sorted':compact,'no_final_lf':packed[:-1],'second_final_lf':packed+b'\n',
                  'crlf':packed.replace(b'\n',b'\r\n'),'uppercase':packed[:355]+packed[355:451].upper()+packed[451:],
                  'version':packed.replace(b'"version": 1,',b'"version": 2,'),
                  'size':packed.replace(b'1192099840',b'1192099841'),'extra_key':packed.replace(b'"manifest": {',b'"extra": 1, "manifest": {')}
        # The first fixture's PCR0 may contain no letters for other synthetic input values.
        variants={k:v for k,v in variants.items() if v!=packed}
        old_mf=dict(reversed(tuple(mf.items())))
        _,alternate=make_public(b''.join(d),fields,old_mf,values)
        if json.loads(alternate)!=parsed or alternate==packed:raise ValueError('alternate manifest order fixture is not semantically equal')
        variants['reordered_packager_manifest']=alternate
        for i,(a,b) in enumerate(RANGES):
            value=bytearray(packed);value[a]=ord('1') if value[a]==ord('0') else ord('0');variants[f'alter_{NAMES[i]}']=bytes(value)
        if accepts(fields,variants.values())!=['false']*len(variants):raise ValueError('accepted a nonmatching raw policy')
        out={'wire_sha256':digest(packed),'rejected':sorted(variants),'packager_normalized_pcr_case':True}
        if label=='all_hex_digits':
            count=subprocess.check_output([exe,'alter',fields],text=True,timeout=90).split()
            if count!=['172125','675','256']:raise ValueError('byte change or length accepted')
            out['all_single_byte_substitutions']=int(count[0]);out['truncations']=int(count[1]);out['one_byte_suffixes']=int(count[2])
        summary[label]=out
    # Demonstrate the packager's live-PCR condition, independent of structural encoding.
    zeros=['00'*48,'01'*48,'02'*48]
    try:make_public(b''.join(d),fields,mf,zeros)
    except ValueError:summary['packager_rejects_debug_pcr']=True
    else:raise ValueError('packager accepted zero PCR')
    return summary

def verify(w,v):
    for name,pin in TOOLS.items():
        if sha(v.parent/name)!=pin:raise ValueError('different pinned verifier '+name)
    normal=packager_profile();src=SOURCE.read_text();entry=w/'policy.rs';entry.write_text(src)
    harness=w/'lib.rs';harness.write_text('#![no_std]\ninclude!("policy.rs");\n')
    args=[v,'--num-threads','1','--triggers-mode','silent','--crate-name','policy','--crate-type','lib','--out-dir',w]
    _,log=run([*args,'--no-cheating','--compile',harness],w)
    m=re.search(r'^verification results:: (\d+) verified, 0 errors\s*$',log,re.M)
    if not m or 'partial verification' in log:raise ValueError('failed strict policy wire replay\n'+log)
    controls={}
    for name,fn,old,new in CASES:
        if old==new or src.count(old)!=1:raise ValueError('ambiguous control '+name)
        entry.write_text(src.replace(old,new))
        try:rc,err=run([*args,'--verify-only-module','release_policy_wire','--verify-function','*'+fn,harness],w,False)
        finally:entry.write_text(src)
        failure=re.search(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied|invariant not satisfied at end of loop body)$',err,re.M)
        if not rc or not failure or 'policy.rs:' not in err or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?',err,re.M) or re.search(r'error\[E|resource limit|rlimit|timeout|internal error',err,re.I):
            raise ValueError('invalid semantic control '+name+'\n'+err)
        controls[name]=failure[1]
    with tempfile.TemporaryDirectory(prefix='wire-exe-',dir=os.environ.get('ZDR_EXEC_TMP','/tmp')) as tmp:
        exe=Path(tmp)/'wire'
        run(['rustc','--edition=2021','-C','opt-level=s','-C','strip=symbols','-L',f'dependency={v.parent}',
            '--extern',f'policy={w}/libpolicy.rlib',VECTORS,'-o',exe],w)
        samples=fixtures(w,exe)
    inputs=(Path(__file__).resolve(),SOURCE,VECTORS,HERE/'README.md',DEPLOY/'package.py',DEPLOY/'build.sh',Path(package.gate.__file__).resolve())
    return dict(inputs_sha256={relative(p):sha(p) for p in inputs},tools_sha256=TOOLS,strict_policy_wire=int(m[1]),
                wire_bytes=675,no_std_harness_sha256=sha(harness),digest_order=list(NAMES),digest_ranges=list(map(list,RANGES)),normal_manifest_order=normal,
                packager_fixtures=samples,semantic_controls=controls)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    args=parser.parse_args()
    if not args.verus:parser.error('source scripts/env.sh or supply --verus')
    with tempfile.TemporaryDirectory(prefix='release-policy-wire-') as tmp:
        print(json.dumps(verify(Path(tmp),args.verus.resolve()),indent=2,sort_keys=True))
