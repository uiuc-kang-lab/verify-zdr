import importlib.util
from pathlib import Path
import shutil

HERE=Path(__file__).resolve().parent


def module(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    out=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(out)
    return out


def once(s,old,new):
    if s.count(old)!=1:
        raise ValueError('changed application source: '+old[:72])
    return s.replace(old,new)


def stage(root,w,v):
    import hashlib,json
    t=root/'proof/transparent-issued-service'
    parent=module('transparent_parent',t/'check.py')
    entry,_=parent.stage(root,w,v)
    receipt=json.loads((t/'evidence.json').read_bytes())
    sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    if {p.name:sha(p) for p in entry.parent.glob('*.rs')}!=receipt['staged_sha256']:
        raise ValueError('changed transparent service stage')
    src=entry.parent
    ref=(t/'port.rs').read_text()
    old=ref[ref.index('pub fn application<'):ref.index('// Match and refusal')].strip()
    if not old.endswith('}'):
        raise ValueError('missing original application close')
    new=once(old,'pub fn application<','pub fn application_posted<')
    new=once(new,'g:Grant<Live<P,N>,I,H>)','g:Grant<Live<P,N>,I,H>,posted:&crate::header::Forwarded)')
    new=once(new,'&&& p.owner()==old.owner()', '&&& c.request==posted.bytes()\n            &&& p.owner()==old.owner()')
    new=once(new,'    let ghost before=handler;', '''    if !posted.matches(req){return Err(Closed{id,io,handler});}
    let ghost before=handler;''')
    bridge=src/'bridge.rs'
    bridge.write_text(bridge.read_text()+'\nverus! {\n'+new+'\n}\n'+(HERE/'serve.rs').read_text())
    access=(root/'proof/native-encoder-access/decode.rs').read_text().split('fn main()')[0]
    (src/'encoder_access.rs').write_text(access)
    for name,file in {'header':'header','private_peer':'peer','issued_joint':'join'}.items():
        shutil.copyfile(HERE/(file+'.rs'),src/(name+'.rs'))
    entry.write_text(entry.read_text()+'\npub mod encoder_access;pub mod header;pub mod private_peer;pub mod issued_joint;\n')

    prior=root/'proof/stopped-private-receipt-header'
    previous=root/'proof/request-header-source-view'
    cuts=(previous/'cuts.rs').read_text()
    pieces=[cuts[cuts.index('pub open spec fn header('):cuts.index('pub open spec fn width(')],
            cuts[cuts.index('pub proof fn header_value('):cuts.index('pub proof fn optimal(')],
            cuts[cuts.index('pub open spec fn third('):cuts.rindex('}')]]
    (src/'stopped_cuts.rs').write_text('use vstd::prelude::*;use crate::offer;verus! {\n'+''.join(pieces)+'}\n')
    ob=(prior/'observer.rs').read_text()
    latch=ob[ob.index('pub open spec fn latch('):ob.index('pub open spec fn directed')]
    read=ob[ob.index('pub struct Reading'):ob.index('// A single suffix')]
    (src/'stopped_reading.rs').write_text('use vstd::prelude::*;use crate::stopped_cuts::{third,pass};verus! {\n'
        +'pub type Bytes=Seq<u8>;pub type Guess=Option<Bytes>;\n'+latch+read+'}\n')
    tester=once((prior/'tester.rs').read_text(),'use crate::{cuts,observer::{self,Reading}};',
        'use crate::{stopped_cuts as cuts,stopped_reading as observer};use crate::stopped_reading::Reading;')
    (src/'stopped_tester.rs').write_text(tester)
    shutil.copyfile(HERE/'experiment.rs',src/'issued_experiment.rs')
    entry.write_text(entry.read_text()+'pub mod stopped_cuts;pub mod stopped_reading;pub mod stopped_tester;pub mod issued_experiment;\n')
    shutil.copyfile(HERE/'worlds.rs',src/'issued_worlds.rs')
    entry.write_text(entry.read_text()+'pub mod issued_worlds;\n')
    return entry
