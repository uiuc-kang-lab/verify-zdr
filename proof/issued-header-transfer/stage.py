"""Extend the exact causal service with one observable production raw return."""
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil

HERE=Path(__file__).resolve().parent
CAUSAL='proof/causal-issued-application/evidence.json'
SOURCE='proof/request-header-source-view/evidence.json'
NATIVE='proof/model-decoder/client_transport_handoff_evidence.json'
PARENTS={NATIVE:'1f55bf4ac42b560198ce3973db94894b55b53d363f3caa9394830194d4d8c6dd',CAUSAL:'b2c37a4a170fe15cf1b5a3e447f6532cc3d3c42b81d22cc797e7391622f43234',
         SOURCE:'fbe5402a6265f6ba5ff85c38948200c71a322c1d0702522ab4cc0a3be0c7e0ce'}


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def module(name,p):
    spec=importlib.util.spec_from_file_location(name,p)
    m=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def stage(root,w,v):
    for path,pin in PARENTS.items():
        if sha(root/path)!=pin:raise ValueError('changed proof parent '+path)
    parent=json.loads((root/CAUSAL).read_bytes())
    entry=module('causal_stage',(root/CAUSAL).with_name('stage.py')).stage(root,w,v)
    src=entry.parent
    if {p.name:sha(p) for p in src.glob('*.rs')}!=parent['staged_sha256']:
        raise ValueError('changed issued application stage')
    source=module('source_writer',(root/SOURCE).with_name('stage.py')).stage(root,w/'source')
    sr=json.loads((root/SOURCE).read_bytes())
    if sha(source)!=sr['staged_writer_sha256']:raise ValueError('source writer differs')
    code=source.read_text().replace('use confined_boundary::','use crate::')
    # Strengthen the original loop's postcondition; the two added assertions
    # occur before continuing or leaving the original transfer loop.
    start=code.index('pub fn retry<')
    end=code.index('pub open spec fn framing',start)
    retry=code[start:end]
    anchor='    ensures final(stream).valid()'
    retry=retry.replace(anchor,"""    ensures forall|j:int| old(stream).log().len()<=j<final(stream).log().len()-1 ==>
            #[trigger] crate::header_lockstep::live(final(stream).log()[j].result),
        !ok ==> final(stream).log().len()>old(stream).log().len()
            && !crate::header_lockstep::live(final(stream).log().last().result),
        final(stream).valid()""")
    anchor='        invariant stream.valid()'
    retry=retry.replace(anchor,"""        invariant forall|j:int| old(stream).log().len()<=j<stream.log().len() ==>
                #[trigger] crate::header_lockstep::live(stream.log()[j].result),
            stream.valid()""")
    anchor='        match step {'
    retry=retry.replace(anchor,"""        proof {
            assert forall|j:int| old(stream).log().len()<=j<stream.log().len()-1
                implies #[trigger] crate::header_lockstep::live(stream.log()[j].result) by {
                assert(stream.log()[j]==old_log[j]);
            }
        }
        match step {""")
    (src/'header_source.rs').write_text(code[:start]+retry+code[end:])
    for dest,extra in [('stream.rs','raw.rs'),('header.rs','transfer.rs'),('issued_experiment.rs','checkpoint.rs')]:
        with (src/dest).open('a') as f:f.write('\n'+(HERE/extra).read_text())
    with entry.open('a') as f:f.write('\npub mod header_source; pub mod header_lockstep;\n')
    shutil.copyfile(HERE/'lockstep.rs',src/'header_lockstep.rs')
    return entry
