import os
import re
import subprocess
from pathlib import Path
import json
import hashlib

def run(hol,work,here):
    manifest=here.parent/'client-sha384/evidence.json'
    sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    if sha(manifest)!='0c79fc6f7fdc1aba146532240dd52d027f955c56abfd10ac9fecdb5321d01ddb':raise ValueError('HOL inventory')
    inventory=json.loads(manifest.read_bytes())['upstream']['hol_light']['source_sha256']
    for path,h in inventory.items():
        if sha(hol/path)!=h:raise ValueError('changed HOL source '+path)
    curve=(hol/'EC/nistp384.ml').read_text()
    pdef,=re.findall(r'let p_384 = new_definition .*?;;',curve)
    prime,=re.findall(r'let PRIME_P384 = time prove.*?;;',curve,re.S)
    p=2**384-2**128-2**96+2**32-1
    if f'p_384 = {p}`' not in pdef:raise ValueError('wrong field')
    env=dict(os.environ,HOLLIGHT_DIR=str(hol),HOLLIGHT_USE_MODULE='1')
    def exec_(cmd,cwd):
        r=subprocess.run(cmd,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=900)
        if r.returncode:raise ValueError(r.stdout[-3500:].decode(errors='replace'))
        return r.stdout
    (work/'driver.ml').write_text('needs "Library/pocklington.ml";;\n'+pdef+'\n'+prime+'\n')
    exec_(['ocaml','./inline_load.ml',str(work/'driver.ml'),str(work/'fieldlib.ml')],hol)
    prior=(here.parent/'client-p384-affine/affine.ml').read_text()
    (work/'article.ml').write_text('open Hol_lib;; open Hol_loader;; open Fieldlib;;\n'+prior+'\n'+(here/'field_power.ml').read_text())
    for n in ('fieldlib','article'):exec_([hol/'hol.sh','compile',n+'.ml','-I',work,'-w','-a'],work)
    exec_([hol/'hol.sh','link','-I',work,'fieldlib.cmx','article.cmx','-o','field_power_kernel'],work)
    result=exec_([work/'field_power_kernel'],work)
    if b'P384_FIELD_POWER_CLOSED' not in result:raise ValueError('field power theorem failed')
    return ['FIELD_POWER_BOUND','FIELD_POWER_ONE','FIELD_POWER_STEP','FIELD_POWER_DECODE','FIELD_POWER_ZERO','FIELD_POWER_INVERSE']
