"""Replay the native column schedule’s signed-digit induction in stock HOL Light."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent

def run(hol):
    hol=hol.resolve()
    manifest=HERE.parent/'client-sha384/evidence.json'
    if hashlib.sha256(manifest.read_bytes()).hexdigest()!='0c79fc6f7fdc1aba146532240dd52d027f955c56abfd10ac9fecdb5321d01ddb':
        raise ValueError('changed HOL Light source manifest')
    inventory=json.loads(manifest.read_bytes())['upstream']['hol_light']['source_sha256']
    for p,expected in inventory.items():
        if hashlib.sha256((hol/p).read_bytes()).hexdigest()!=expected:raise ValueError('changed HOL source '+p)
    env=dict(os.environ,HOLLIGHT_DIR=str(hol),HOLLIGHT_USE_MODULE='1')
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        (work/'article.ml').write_text('open Hol_lib;;\n'+(HERE/'horner.ml').read_text())
        for cmd in ([hol/'hol.sh','compile','article.ml','-I',work,'-w','-a'],
                    [hol/'hol.sh','link','-I',work,'article.cmx','-o','horner'],
                    [work/'horner']):
            result=subprocess.run(cmd,cwd=work,env=env,capture_output=True,timeout=300)
            if result.returncode:raise ValueError((result.stdout+result.stderr)[-1600:].decode(errors='replace'))
        if b'P384_WNAF_HORNER_CLOSED' not in result.stdout:raise ValueError('missing HOL conclusion')
    return dict(source_files=len(inventory),closed=['NATIVE_HIGH_APPEND','P384_WNAF_HORNER','P384_WNAF_FROM_INFINITY',
                            'P384_WNAF_PAD_VALUE','P384_WNAF_PAD_DIGIT','P384_WNAF_TWO_ROW_HORNER'])
