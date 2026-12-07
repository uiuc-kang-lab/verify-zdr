"""Join the exact two checked parent Verus stages, without replacing their types."""
from pathlib import Path
from hashlib import sha256
import importlib.util
import json
import shutil
HERE=Path(__file__).resolve().parent
BASE='8d4b2210928da7f960002af56c94efa6af418fb6'
LAW='proof/joint-workload-refinement/evidence.json'
EXEC='proof/issued-execution-history/evidence.json'
RISK='proof/entropy-key-hazards/evidence.json'
PINS={LAW:'59ecb3ba605ec3074ea099af4521b5c6128db60c4252dab85ed83d4b2cf6232b',
      EXEC:'664b5a7d2e85dd2b11b5fb7acb8cfd8ab55ee604a35448da67dfc31dfb1c27c9',
      RISK:'179836acf4716d9f966bda637fb4b75f81c9c819d375f042889b37d64c53bca2'}
def sha(p):return sha256(p.read_bytes()).hexdigest()
def load(name,path):
    s=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
def receipts(root):
    for k,pin in PINS.items():
        if sha(root/k)!=pin:raise ValueError('different selected parent '+k)
    result={k:json.loads((root/k).read_bytes()) for k in PINS}
    for item in result.values():
        for path,digest in item['inputs_sha256'].items():
            if sha(root/path)!=digest:raise ValueError('changed selected original source '+path)
    return result
def stage(root,scratch):
    e=receipts(root)
    x=load('selected_execution_stage',(root/EXEC).with_name('stage.py'))
    v=x.parents(root,root)
    parent,app=x.workload(root,root,scratch,v)
    if x.table(app.parent)!=e[EXEC]['staged_sha256']['workload']:raise ValueError('changed reached-application stage')
    risk=load('selected_entropy_stage',(root/RISK).with_name('stage.py'))
    h=risk.stage(root,scratch/'hazard')
    if x.table(h.parent)!=e[RISK]['staged_sha256']:raise ValueError('changed stopped entropy stage')
    for p in h.parent.glob('*.rs'):
        if p!=h:shutil.copyfile(p,app.parent/p.name)
    with app.open('a') as f:f.write(h.read_text()+'pub mod schedule;pub mod compose;\n')
    for name in ('schedule.rs','compose.rs'):shutil.copyfile(HERE/name,app.parent/name)
    return parent,app
