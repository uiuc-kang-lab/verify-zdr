"""Run the protected request adapter on locally signed stock padded peers."""
import importlib.util
import json
from pathlib import Path
import tempfile
from unittest.mock import patch

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
PARENT=HERE.parent/'padded-private-return'


def module(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    m=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


formal=module("protected_request_proof",HERE/"check.py")
fixture=module("protected_return_native",PARENT/"native.py")


def run(work,name,peer,modules,rows):
    add=fixture.formal.add_game
    def add_request(lib):
        add(lib)
        formal.install(lib)
        # In the no_std Cargo crate its inner attributes must be the first lines.
        declaration='#[cfg(verus_keep_ghost)] pub mod stock_submission;\n'
        body=lib.read_text()
        if not body.startswith(declaration):raise ValueError('stock module declaration')
        lib.write_text(body[len(declaration):]+declaration)
    with patch.object(fixture.formal,"add_game",add_request):
        return fixture.run(work,name,peer,modules,rows)


def check(work):
    helpers=(PARENT/'peer.rs').read_text().split('fn main()')[0]
    old='assert_eq!(req,b"input");'
    if helpers.count(old)!=1:raise ValueError('different inner handler')
    peer=helpers.replace(old,'assert_eq!(req,b"ZNR1\\0\\0\\0\\x03private input");')+(HERE/'peer.rs').read_text()
    rows=run(work,'original_request_peer',peer,[],[
        'complete: request=16425 response=61474 receipt=36 private=6',
        'short: request=16425 response=61474 receipt=35 private=0',
        'different authenticated request: no invocation or published frame',
        'wrong protected ID: no invocation or published frame'])
    files=[HERE/'peer.rs',HERE/'native.py',HERE/'evidence.json',PARENT/'peer.rs',PARENT/'native.py',PARENT/'native-evidence.json']
    return dict(rows=rows,inputs_sha256={str(f.relative_to(ROOT)):formal.parent.sha(f) for f in files})

if __name__=="__main__":
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(tmp)),sort_keys=True,indent=2))
