"""Build the pinned HOL Light field-primality certificate and affine article."""
import os
import hashlib
import json
from pathlib import Path
import re
import subprocess


def build(hol,work,article):
    manifest=Path(__file__).resolve().parents[1]/'client-sha384/evidence.json'
    sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    if sha(manifest)!='0c79fc6f7fdc1aba146532240dd52d027f955c56abfd10ac9fecdb5321d01ddb':
        raise ValueError('changed HOL Light inventory')
    inventory=json.loads(manifest.read_bytes())['upstream']['hol_light']['source_sha256']
    for path,expected in inventory.items():
        if sha(hol/path)!=expected:raise ValueError('changed HOL Light source '+path)
    text=(hol/'EC/nistp384.ml').read_text()
    definition,=re.findall(r'let p_384 = new_definition .*?;;',text)
    prime,=re.findall(r'let PRIME_P384 = time prove.*?;;',text,re.S)
    modulus=2**384-2**128-2**96+2**32-1
    if f'p_384 = {modulus}`' not in definition:raise ValueError('different P-384 field')
    driver=work/'driver.ml'
    driver.write_text('needs "Library/pocklington.ml";;\n'+definition+'\n'+prime+'\n')
    env=dict(os.environ,HOLLIGHT_DIR=str(hol),HOLLIGHT_USE_MODULE='1')
    def exec_(cmd,cwd):
        res=subprocess.run(cmd,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=900)
        if res.returncode:raise ValueError(res.stdout[-1800:].decode(errors='replace'))
        return res.stdout
    lib=work/'fieldlib.ml'
    exec_(['ocaml','./inline_load.ml',str(driver),str(lib)],hol)
    (work/'article.ml').write_text('open Hol_lib;; open Hol_loader;; open Fieldlib;;\n'+article.read_text())
    for name in ('fieldlib','article'):
        exec_([hol/'hol.sh','compile',name+'.ml','-I',work,'-w','-a'],work)
    exec_([hol/'hol.sh','link','-I',work,'fieldlib.cmx','article.cmx','-o','affine_kernel'],work)
    result=exec_([work/'affine_kernel'],work)
    if b'P384_AFFINE_X_CLOSED' not in result:raise ValueError('missing stock HOL conclusions')
    return dict(field_prime_hex=f'{modulus:096x}',radix_bits=384,hol_source_files=len(inventory),
                closed_theorems=['P384_FIELD_INVERSE','P384_MONT_UNIT','P384_MONT_PRODUCT','P384_MONT_DECODE','P384_PROJECTIVE_X'])
