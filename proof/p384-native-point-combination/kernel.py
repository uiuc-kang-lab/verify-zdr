"""Cold proof of the abstract group operation interface used by the scalar loop."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def verify(root,here,hol,work):
    prior=root/'proof/client-sha384/evidence.json'
    if sha(prior.read_bytes())!='0c79fc6f7fdc1aba146532240dd52d027f955c56abfd10ac9fecdb5321d01ddb':
        raise ValueError('wrong upstream HOL inventory')
    pins=json.loads(prior.read_bytes())['upstream']['hol_light']['source_sha256']
    for name,digest in pins.items():
        if sha((hol/name).read_bytes())!=digest:
            raise ValueError('different upstream HOL source: '+name)
    stock=(hol/'Library/grouptheory.ml').read_text()
    basic=stock[stock.index('let group_tybij ='):stock.index('let ABELIAN_GROUP_MUL_CANCEL_LEMMA =')]
    group='open Hol_lib;; open Hol_loader;;\n'+basic
    body='open Hol_lib;; open Hol_loader;; open Native_group;;\n'+(here/'group.ml').read_text()
    curve=(hol/'EC/nistp384.ml').read_text()
    parts=[]
    for name in ('p_384','n_384','PRIME_P384','PRIME_N384'):
        (part,)=re.findall(r'^let '+name+r' = .*?;;',curve,re.M|re.S)
        parts.append(part)
    (work/'stock.ml').write_text('needs "Library/pocklington.ml";;\n'+'\n'.join(parts))
    inverse='open Hol_lib;; open Hol_loader;; open Native_order;;\n'+(here/'reciprocal.ml').read_text()
    (work/'inverse.ml').write_text(inverse)
    (work/'native_group.ml').write_text(group)
    (work/'body.ml').write_text(body)
    commands=[('inline',['ocaml',hol/'inline_load.ml',work/'stock.ml',work/'native_order.ml']),
              ('primality',[hol/'hol.sh','compile','native_order.ml','-w','-a']),
              ('inverse',[hol/'hol.sh','compile','inverse.ml','-I','.','-w','-a']),
              ('stock',[hol/'hol.sh','compile','native_group.ml','-w','-a']),
              ('proof',[hol/'hol.sh','compile','body.ml','-I','.','-w','-a']),
              ('link',[hol/'hol.sh','link','-I','.','native_order.cmx','inverse.cmx','native_group.cmx','body.cmx','-o','proof.native']),
              ('kernel',[work/'proof.native'])]
    env=os.environ|{'TMPDIR':str(work),'HOLLIGHT_DIR':str(hol),'HOLLIGHT_USE_MODULE':'1'}
    for name,cmd in commands:
        log=work/(name+'.log')
        with log.open('wb') as stream:
            p=subprocess.run(cmd,cwd=hol if name=='inline' else work,stdout=stream,stderr=subprocess.STDOUT,env=env,timeout=700)
        if p.returncode:
            raise ValueError(name+': '+log.read_text(errors='replace')[-800:])
    output=log.read_text(errors='replace')
    statements={name:sha(text.strip().encode()) for name,text in re.findall(r'(?ms)^BEGIN (NATIVE_[A-Z_]+)\n(.*?)^END\n',output)}
    if set(statements)!={'NATIVE_BASIS_ADD','NATIVE_BASIS_NEG','NATIVE_BASIS_ENDPOINTS','NATIVE_BOTH_RECIPROCALS'} or 'NATIVE_TWO_SCALAR_BASIS_CLOSED' not in output:
        raise ValueError('incomplete HOL export')
    return dict(checked_sources=len(pins),group_prefix_sha256=sha(basic.encode()),statements_sha256=statements,
                article_sha256=sha(body.encode()),inverse_interface_sha256=sha(inverse.encode()),
                curve_certificates_sha256=sha('\n'.join(parts).encode()))
