#!/usr/bin/env python3
"""Check measured application observer projection and the captured stop-summary separation."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

import check_recorded_setup_export as parent
from public_observer_projection_vectors import vectors

HERE,ROOT=parent.HERE,parent.ROOT
ARTICLE=HERE/'public_observer_projection.rs'
CAPTURE=HERE/'public_observer_projection_capture.rs'
PARENT=HERE/'recorded_setup_export_evidence.json'
PINS={PARENT:'55a0b83f193db5d922f24024a9052edd2fe0f876032be13ff8d8e2ea8f14240f',
      HERE/'measured_application_evidence.json':'54cca1ff1cc4e1bf0df492a2b73a3396bda79c7e89c8c34373074109885f7f6e'}
sha=parent.packet.sha
flags=parent.flags


def parents(v):
    parent.parents(v)
    for p,h in PINS.items():
        parent.packet.checked(p,h)
        doc=json.loads(p.read_bytes())
        for name,digest in (doc['parents_sha256']|doc['inputs_sha256']).items():
            parent.packet.checked(ROOT/name,digest)
        for name,digest in doc['tools_sha256'].items():
            parent.packet.checked(v.parent/name,digest)
    return json.loads(PARENT.read_bytes())


def stage(bundle):
    entry=parent.stage(bundle)
    data=json.loads(PARENT.read_bytes())
    parent.packet.checked(PARENT,PINS[PARENT])
    parent.packet.checked(entry,data['staged_entry_sha256'])
    parent.packet.checked(entry.with_name('sequential_packet_driver.rs'),data['staged_sequential_driver_sha256'])
    for path in (parent.ARTICLE,parent.LABEL):
        parent.packet.checked(entry.with_name(path.name),data['inputs_sha256'][str(path.relative_to(ROOT))])
    with entry.open('a') as file:
        for path in (ARTICLE,CAPTURE):
            shutil.copyfile(path,entry.with_name(path.name))
            file.write(f'\ninclude!("{path.name}");\n')
    return entry


CASES=(
    (ARTICLE,'same_ticket','drop_environment_feedback','(v.env)(q(prefix),h)','(v.env)(q(prefix),Seq::empty())'),
    (ARTICLE,'same_ticket','drop_host_signal','(v.host)(q(prefix),h,signal)','(v.host)(q(prefix),h,Seq::empty())'),
    (ARTICLE,'same_ticket','skip_common_handoff','&&& (a.prefix.handoff)(e.1)==(b.prefix.handoff)(z.1)','&&& true'),
    (ARTICLE,'same_ticket','omit_current_coin_prefix','==(b.sampler.draw)(z,i,raw.take((i+1)*h.bits_per_round as int)))\n}','==(b.sampler.draw)(z,i,raw.take(i*h.bits_per_round as int)))\n}'),
    (ARTICLE,'test_on_arm','accept_unrelated_setup_law','image(xs,ys,|e:End<S,V>|endpoint(q,place,e))','true'),
    (ARTICLE,'same_ticket','discard_actual_suffix','{(q(t.0),t.1)}','{(q(t.0),Seq::empty())}'),
    (ARTICLE,'application','waive_reverse_rich_bound','&& x<=y+c && y<=x+c}),','&& x<=y+c}),'),
    (ARTICLE,'disclosure','allow_future_hidden_seed','requires public(ka)==public(kb),select','requires select'),
    (CAPTURE,'online','prepend_later_attempt','stream(xs.drop_last(),emit)+emit(xs.drop_last(),xs.last())','emit(xs.drop_last(),xs.last())+stream(xs.drop_last(),emit)'),
    (CAPTURE,'recorded','publish_stop_summary_early','Read::Waiting=>Seq::empty(),','Read::Waiting=>terminal(xs,decode,reason,label),'),
    (CAPTURE,'typed','assume_terminal_end','end:reason(xs)','end:mc::End::Terminal'),
    (CAPTURE,'swapped','equate_rich_tests','expectation(right,f)+1','expectation(right,f)'),
)


def controls(w,v,entry):
    result={}
    for original,fn,name,before,after in CASES:
        path=entry.with_name(original.name)
        src=path.read_text()
        if src.count(before)!=1:
            raise ValueError('ambiguous mutation '+name)
        path.write_text(src.replace(before,after))
        try:
            module='public_observer_projection' if original==ARTICLE else 'public_observer_capture'
            code,log=parent.packet.capture([*flags(w,v),'--verify-only-module',module,'--verify-function','*'+fn,entry],w,ok=False)
        finally:
            path.write_text(src)
        error=re.search(r'^error: (assertion failed|requires not satisfied|precondition not satisfied|postcondition not satisfied)$',log,re.M)
        if (not code or not error or original.name+':' not in log
                or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?',log,re.M)
                or re.search(r'error\[E|resource limit|rlimit|timed? ?out|timeout|internal error',log,re.I)):
            raise ValueError('expected failed semantic obligation '+name+'\n'+log)
        result[name]=error[1]
    return result


def finish(w,v,entry,counts,driver):
    doc=parents(v)
    if counts!=doc['strict_addressed_prerequisites'] or driver!=doc['strict_extended_query_driver']:
        raise ValueError('different freshly verified prerequisites')
    parent.packet.checked(w/'multi_query_driver.rs',doc['staged_query_driver_sha256'])
    joined=parent.packet.strict([*flags(w,v),'--no-cheating','--compile','--out-dir',w,entry],w)
    if joined<=doc['strict_joined_article']:
        raise ValueError('missing projection obligations')
    if parent.fixture(w,v)!=doc['public_fixture']:
        raise ValueError('different captured acquisition execution')
    failed=controls(w,v,entry)
    sources=[ARTICLE,CAPTURE,Path(__file__).resolve(),HERE/'public_observer_projection_vectors.py',
             HERE/'public_observer_projection.md',Path(parent.__file__),parent.SAMPLES]
    for path in (ARTICLE,CAPTURE):
        parent.packet.checked(entry.with_name(path.name),sha(path))
    return dict(parents_sha256={str(p.relative_to(ROOT)):d for p,d in PINS.items()},
                inputs_sha256={str(p.relative_to(ROOT)):sha(p) for p in sources},tools_sha256=doc['tools_sha256'],
                strict_addressed_prerequisites=counts,strict_extended_query_driver=driver,strict_joined_article=joined,
                staged_entry_sha256=sha(entry),staged_query_driver_sha256=sha(w/'multi_query_driver.rs'),
                captured_fixture=doc['public_fixture'],semantic_controls=failed,finite_examples=vectors())


def verify(w,v):
    parents(v);counts=parent.base.prior.joint.dependencies(w,v);driver=parent.base.seq.setup.driver(w,v)
    return finish(w,v,stage(w/'population'),counts,driver)


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--verus',type=Path,default=os.getenv('ZDR_VERUS'))
    args=cli.parse_args()
    if not args.verus:
        cli.error('source scripts/env.sh or supply --verus')
    with tempfile.TemporaryDirectory(prefix='public-observer-projection-') as temp:
        result=verify(Path(temp),args.verus.resolve())
    print(json.dumps(result,sort_keys=True,indent=2))
