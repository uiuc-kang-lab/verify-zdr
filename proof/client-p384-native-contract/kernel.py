"""Cold HOL replay of the selected arithmetic circuit and the stock order-primality proof."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def prepare(root,hol,work):
    inventory=root/'proof/client-sha384/evidence.json'
    if sha(inventory.read_bytes())!='0c79fc6f7fdc1aba146532240dd52d027f955c56abfd10ac9fecdb5321d01ddb':
        raise ValueError('wrong upstream HOL inventory')
    sources=json.loads(inventory.read_bytes())['upstream']['hol_light']['source_sha256']
    for name,h in sources.items():
        if sha((hol/name).read_bytes())!=h:raise ValueError('different HOL source '+name)
    curve=(hol/'EC/nistp384.ml').read_text()
    order,=re.findall(r'let n_384 = new_definition .*?;;',curve)
    prime,=re.findall(r'let PRIME_N384 = time prove.*?;;',curve,re.S)
    driver='needs "Library/pocklington.ml";;\n'+order+'\n'+prime+'\n'
    (work/'load.ml').write_text(driver)
    env=dict(os.environ,HOLLIGHT_DIR=str(hol),HOLLIGHT_USE_MODULE='1',TMPDIR=str(work))
    def run(argv,cwd,log):
        with (work/log).open('wb') as stream:
            result=subprocess.run(argv,cwd=cwd,stdout=stream,stderr=subprocess.STDOUT,env=env,timeout=1000)
        if result.returncode: raise ValueError((work/log).read_text(errors='replace')[-3500:])
    run(['ocaml','./inline_load.ml',str(work/'load.ml'),str(work/'order_base.ml')],hol,'inline.log')
    run([hol/'hol.sh','compile','order_base.ml','-I',str(work),'-w','-a'],work,'order.compile.log')
    return run,len(sources)


def certificate(root,here,hol,work,circuit,run,source_count):
    head='open Hol_lib;; open Hol_loader;; open Order_base;;\n'
    head+=(root/'proof/client-p384-inverse/inverse.ml').read_text()
    # The predecessor's reductions and stock Fermat theorem use the exact same
    # radix and order. The extracted circuit below uses its own native operands.
    prev=(root/'proof/client-p384-inverse-window/window.ml').read_text()
    head+=prev[:prev.index('let p384_square =')]
    article=(here/'contract.ml').read_text()
    nodes='['+';'.join(f'({a},{b})' for a,b in circuit['program'])+']'
    code=head+article+'\nlet () = check_program '+nodes+' '+str(circuit['result'])+';;\n'
    (work/'linked.ml').write_text(code)
    run([hol/'hol.sh','compile','linked.ml','-I',str(work),'-w','-a'],work,'linked.compile.log')
    run([hol/'hol.sh','link','-I',str(work),'order_base.cmx','linked.cmx','-o','verify.native'],work,'link.log')
    run([str(work/'verify.native')],work,'kernel.log')
    log=(work/'kernel.log').read_text(errors='replace')
    if 'NATIVE_P384_FIXED_TOP_INVERSE_AND_SCALARS' not in log:raise ValueError('missing positive HOL export')
    hashes={}
    for record in re.finditer(r'(?ms)^BEGIN_STATEMENT ([A-Z_]+)\n(.*?)^END_STATEMENT\n',log):
        hashes[record[1]]=sha(record[2].strip().encode())
    if set(hashes)!={'NATIVE_INVERSE','NATIVE_REDUCED_SCALARS','NATIVE_INVERSE_RANGE'}:
        raise ValueError('missing closed exports')
    definitions=re.findall(r"(?ms)^BEGIN_NATIVE_ROWS\n(.*?)^END_NATIVE_ROWS\n",log)
    if len(definitions)!=1:raise ValueError("missing checked native graph definition")
    return dict(graph_definition_sha256=sha(definitions[0].strip().encode()),hol_source_files=source_count,generated_article_sha256=sha(code.encode()),statements_sha256=hashes)
