"""Load the actual public scheduler/predictor and shared event theorem."""
from pathlib import Path
import hashlib
import json
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PACKET = HERE.parent/'noise-packets'
OWNED = HERE.parent/'owned-noise-exchange'
SCHEDULER_PIN = '319d53688c543b0192d77a2d5cc993154184980af96b29c6863a54270e79b2e4'
OWNED_PIN = '9b91d44221d70d94cd477e4a32675c030177bbf04a26c3a40eb82e366539319f'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def add_events(root):
    dst=root.with_name('packet_events.rs')
    if dst.exists():
        raise ValueError('duplicate event module')
    shutil.copyfile(HERE/'events.rs',dst)
    with root.open('a') as file:
        file.write('\n#[cfg(verus_keep_ghost)] pub mod packet_events;\n')
    return root


def endpoint(work):
    path=OWNED/'evidence.json'
    if sha(path)!=OWNED_PIN:
        raise ValueError('different owned application')
    root,_=runpy.run_path(str(OWNED/'stage.py'))['stage'](work)
    for name,digest in json.loads(path.read_bytes())['staged_modules_sha256'].items():
        if sha(root.parent/name)!=digest:
            raise ValueError('different owned endpoint stage '+name)
    return add_events(root)


def between(source,start,end):
    return source[source.index(start):source.index(end,source.index(start))]


def scheduler(work,verus):
    path=PACKET/'response_origin_uniqueness_evidence.json'
    if sha(path)!=SCHEDULER_PIN:
        raise ValueError('different public predictor')
    sys.path.insert(0,str(PACKET))
    try:
        from check_response_origin_uniqueness import parent_reports, stage
    finally:
        sys.path.pop(0)
    work.mkdir(exist_ok=True,parents=True)
    root,comparison=stage(work,parent_reports(verus))
    add_events(root)
    # The executable lookup keeps Ghost<Query> in the Rust type signature.
    root.write_text(root.read_text().replace('#[cfg(verus_keep_ghost)] pub mod packet_events;', 'pub mod packet_events;'))
    shutil.copyfile(HERE/'examples.rs',root.with_name('packet_examples.rs'))
    dummy=between((PACKET/'length_dummy.rs').read_text(),'#[derive(Clone,Copy,PartialEq,Eq)]','pub open spec fn synthetic_id')
    offer=(ROOT/'tee/boundary/src/offer.rs').read_text()
    word=between(offer,'pub open spec fn word_bytes','pub fn read_word')
    wire=(ROOT/'tee/boundary/src/packet_game.rs').read_text()
    frame=between(wire,'pub open spec fn packet_frame','pub open spec fn receipt_digest')
    public='use vstd::prelude::*;\npub mod offer {use vstd::prelude::*; verus!{\n'+word+'}}\nverus!{\n'+dummy+frame+'}\n'
    root.with_name('packet_export.rs').write_text(public.replace('fn packet_frame(','fn frame('))
    with root.open('a') as file:
        file.write('\npub mod packet_export;\n#[cfg(verus_keep_ghost)] pub mod packet_examples;\n')
        file.write((HERE/'scheduler.rs').read_text())
    return root,comparison
