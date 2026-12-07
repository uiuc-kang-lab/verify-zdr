"""Verify protected request routing with the original issued responder and private result capability."""
import importlib.util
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
PARENT=HERE.parent/"padded-private-return"
spec=importlib.util.spec_from_file_location("return_proof",PARENT/"check.py")
parent=importlib.util.module_from_spec(spec)
spec.loader.exec_module(parent)


def install(lib):
    src=lib.parent
    child=src/"original_request.rs"
    child.write_bytes((HERE/"request.rs").read_bytes())
    # Surface canonical open fields already established by operations::open.
    issued=src/"issued.rs"
    old="&&& padded.subrange(4,4+n as int)==m"
    new=old+"""
            &&& padded.len()==13+state.request_limit() && padded[0]==0 && padded[1]==0
            &&& 256*(padded[2] as int)+padded[3] as int==n
            &&& forall|i:int| 4+n<=i<padded.len() ==> #[trigger] padded[i]==0"""
    code=issued.read_text()
    if code.count(old)!=1:raise ValueError('changed issued open')
    issued.write_text(code.replace(old,new))
    sub=src/"stock_submission.rs"
    sub.write_text((HERE.parent/'padded-packet-submission/submission.rs').read_text()+'\n#[path="qualified_stock.rs"] pub mod stock;\n')
    shutil.copyfile(HERE.parent/'padded-stock-operands/stock.rs',src/'qualified_stock.rs')
    original=src/"private_return.rs"
    path=src/"protected_comparison.rs"
    path.write_text(original.read_text()+'\n#[path="original_request.rs"] pub mod private_request;\n')
    declaration="pub mod private_return;"
    root=lib.read_text()
    if root.count(declaration)!=1:raise ValueError("different private return module")
    lib.write_text('#[cfg(verus_keep_ghost)] pub mod stock_submission;\n'+root.replace(declaration,'#[path="protected_comparison.rs"] pub mod private_return;'))
    return child


def stage(exports,work):
    lib,pins=parent.check(exports,work)
    install(lib)
    receipt=PARENT/"evidence.json"
    for f,h in json.loads(receipt.read_bytes())['inputs_sha256'].items():
        if parent.sha(ROOT/f)!=h:raise ValueError(f)
    stock=HERE.parent/"padded-stock-operands/evidence.json"
    for f,h in json.loads(stock.read_bytes())["inputs_sha256"].items():
        if parent.sha(ROOT/f)!=h:raise ValueError(f)
    return lib,[*pins,receipt,stock,HERE/"request.rs",HERE/"check.py"]


def verify(exports,work):
    lib,pins=stage(exports,work)
    flags=[os.environ["ZDR_VERUS"],"--num-threads","1","--crate-type","rlib",
           "--triggers-mode","silent","--import",f"confined_boundary={exports}/confined_boundary.vir",
           "--extern",f"confined_boundary={exports}/libconfined_boundary.rlib"]
    def run(opts):
        return subprocess.run([*flags,*opts,lib],cwd=work,capture_output=True,text=True,timeout=300)
    good=run(['--no-cheating','--compile'])
    count=re.search(r'verification results:: (\d+) verified, 0 errors',good.stdout)
    if good.returncode or not count:raise ValueError(good.stdout+good.stderr)
    child=lib.with_name("original_request.rs")
    source=child.read_text()
    changes=[("feed_dummy_to_handler","&original[9..],&mut response","&stock[9..],&mut response"),
             ("accept_nonstock_request","if request[..n]!=stock[..]","if false"),
             ("omit_protected_id_check","original[1..9]!=[0u8;8][..]","false"),
             ("send_true_response","send_response(pending,&empty,tx","send_response(pending,&response[..len],tx")]
    for label,a,b in changes:
        if source.count(a)!=1:raise ValueError(label)
        child.write_text(source.replace(a,b))
        bad=run(["--verify-only-module","private_return::private_request","--verify-function","publish"])
        if bad.returncode!=1 or not re.search('error: (assertion failed|postcondition not satisfied|precondition not satisfied)',bad.stderr):
            raise ValueError(label+bad.stdout+bad.stderr)
    return dict(verified=int(count[1]),rejected_changes=[r[0] for r in changes],
                inputs_sha256={str(p.relative_to(ROOT)):parent.sha(p) for p in pins})

if __name__=="__main__":
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(verify(Path(sys.argv[1]).resolve(),Path(tmp)),sort_keys=True,indent=2))
