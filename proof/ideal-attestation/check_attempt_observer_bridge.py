#!/usr/bin/env python3
"""Replay both frozen observer articles in the same concrete attempt-format application."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

import check_attempt_event_format as events
import check_public_observer_projection as projection

HERE, ROOT = events.HERE, events.ROOT
ARTICLE = HERE/'attempt_observer_bridge.rs'
VECTORS = HERE/'attempt_observer_bridge_vectors.rs'
EP = HERE/'attempt_event_format_evidence.json'
PP = HERE/'public_observer_projection_evidence.json'
PINS = {EP:'b92973932d692a6c3c5795af598f98f384a09b58c35f4c3253f1ad927860dd60', PP:'1a7cc18b687201f649386f88c54937877432145ccfef2024fb54886aae8a0d02'}
p = events.p


def parents(v):
    events.parents(v)
    projection.parents(v)
    for path,digest in PINS.items():
        p.checked(path,digest)
        doc=json.loads(path.read_text())
        for name,value in (doc['inputs_sha256'] | doc['parents_sha256']).items():
            p.checked(ROOT/name,value)
        for name,value in doc['tools_sha256'].items():
            p.checked(v.parent/name,value)
    return json.loads(EP.read_text()),json.loads(PP.read_text())


def stage(bundle):
    ev=json.loads(EP.read_bytes());proj=json.loads(PP.read_bytes())
    entry=events.stage(bundle/'events')
    source=projection.stage(bundle/'projection')
    p.checked(entry,ev['staged_entry_sha256'])
    p.checked(entry.with_name(events.prior.ARTICLE.name),ev['staged_exporter_sha256'])
    p.checked(source,proj['staged_entry_sha256'])
    parent_hash=projection.PINS[projection.PARENT]
    if events.PIN!=parent_hash:
        raise ValueError('the two articles have different public acquisition parents')
    suffix=''.join(f'\ninclude!("{f.name}");\n' for f in (projection.ARTICLE,projection.CAPTURE))
    ev_suffix=f'\ninclude!("{events.ARTICLE.name}");\n'
    if not entry.read_text().endswith(ev_suffix) or source.read_text()!=entry.read_text()[:-len(ev_suffix)]+suffix:
        raise ValueError('incompatible base application experiment')
    with entry.open('a') as out:
        for path in (projection.ARTICLE,projection.CAPTURE):
            p.checked(source.with_name(path.name),proj['inputs_sha256'][str(path.relative_to(ROOT))])
            shutil.copyfile(source.with_name(path.name),entry.with_name(path.name))
        shutil.copyfile(ARTICLE,entry.with_name(ARTICLE.name))
        out.write(suffix+f'\ninclude!("{ARTICLE.name}");\n')
    return entry


CASES = (
    ('classes','guess_stopped_from_open','else if ev::go(h){1u16}','else if !ev::go(h){1u16}'),
    ('source','accept_another_document','d.encodes::<ev::Event<H>,ev::Codec>(seq::visible(&r.record()),r.row().start.0,ev::go(r.row().start.0)),\n    ensures','true,\n    ensures'),
    ('continuation','erase_suffix_coin_positions','a.coins(h,hz,bits)==b.coins(u,hz,bits)','a.coins(h,hz,bits)==Seq::empty()'),
    ('side_sampler','accept_arbitrary_hidden_extraction','requires side.extract==(|e:End<Retained<G>,V>|e.0),','requires true,'),
    ('read_summary','misreport_terminal_cover','if d.end>=2{2u16}','if d.end>=2{0u16}'),
    ('finish','ignore_oriented_vote','(r,rounds,width,bits,flip);','(r,rounds,width,bits,false);'),
    ('finish','drop_the_existing_queue','o.2.calls@==z.prefix+extra','o.2.calls@==extra'),
    ('measured','waive_weighted_endpoint_correspondence','projection::image(a.actual(oa),b.actual(ob),|e:End<Retained<G>,ev::Event<H>>|(e.0,summary(e.1))),','true,'),
)



def controls(w,v,entry):
    path=entry.with_name(ARTICLE.name);src=path.read_text();out={}
    for fn,name,old,new in CASES:
        if src.count(old)!=1:
            raise ValueError('ambiguous mutation '+name)
        path.write_text(src.replace(old,new))
        try:
            rc,log=p.capture([*events.flags(w,v),'--verify-only-module','attempt_observer_bridge','--verify-function','*'+fn,entry],w,ok=False)
        finally:
            path.write_text(src)
        err=re.search(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied|requires not satisfied)$',log,re.M)
        if (not rc or not err or ARTICLE.name+':' not in log or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?',log,re.M)
                or re.search(r'error\[E|resource limit|rlimit|timed? ?out|timeout|internal error',log,re.I)):
            raise ValueError('expected a failed semantic obligation '+name+'\n'+log)
        out[name]=err[1]
    return out


def fixture(w,v):
    with tempfile.TemporaryDirectory(prefix='attempt-observer-',dir=os.getenv('ZDR_EXEC_TMP','/tmp')) as tmp:
        exe=Path(tmp)/'fixture'
        p.capture(['rustc','--edition=2021','-C','opt-level=s','-C','strip=symbols','-L',f'dependency={w}',
                   '-L',f'dependency={v.parent}','--extern',f'vstd={v.parent}/libvstd.rlib',
                   '--extern',f'reached_packet_application={w}/libattempt_event_format.rlib',
                   '--extern',f'query_driver={w}/libquery_driver.rlib',VECTORS,'-o',exe],w)
        _,log=p.capture([exe],w)
    lines=log.strip().splitlines()
    if lines!=['ready 1 5 6','denied 2 4 4','silent-flipped 2 5 5','policy 0 3 3','empty-limit 0 0 0','empty-policy 0 0 0']:
        raise ValueError('different ordered public-queue fixture results')
    return lines


def finish(w,v,entry,counts,driver):
    ev,proj=parents(v)
    for doc in (ev,proj):
        if counts!=doc['strict_addressed_prerequisites'] or driver!=doc['strict_extended_query_driver']:
            raise ValueError('different verified imports')
        p.checked(w/'multi_query_driver.rs',doc['staged_query_driver_sha256'])
    n=p.strict([*events.flags(w,v),'--no-cheating','--compile','--out-dir',w,entry],w)
    if n<=max(ev['strict_joined_article'],proj['strict_joined_article']):
        raise ValueError('missing specialization obligations')
    return evidence(w,entry,counts,driver,n,fixture(w,v),controls(w,v,entry),proj)


def evidence(w,entry,counts,driver,n,examples,negative,proj):
    inputs=(Path(__file__).resolve(),ARTICLE,VECTORS,HERE/'attempt_observer_bridge.md',Path(events.__file__),
            Path(projection.__file__),HERE/'sequential_packet_vectors.rs')
    return dict(inputs_sha256={str(i.relative_to(ROOT)):p.sha(i) for i in inputs},parents_sha256={str(i.relative_to(ROOT)):h for i,h in PINS.items()},
                strict_joined_article=n,strict_extended_query_driver=driver,strict_addressed_prerequisites=counts,
                staged_entry_sha256=p.sha(entry),staged_experiment_sha256=events.prior.base.prior.joint.staged_sources(entry.parents[2]),
                staged_query_driver_sha256=p.sha(w/'multi_query_driver.rs'),
                tools_sha256=proj['tools_sha256'],semantic_controls=negative,typed_fixture=examples)


def verify(w,v):
    parents(v);counts=events.prior.base.prior.joint.dependencies(w,v);driver=events.prior.base.seq.setup.driver(w,v)
    return finish(w,v,stage(w/'bridge'),counts,driver)


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--verus',type=Path,default=os.getenv('ZDR_VERUS'))
    args=cli.parse_args()
    if not args.verus:
        cli.error('source scripts/env.sh or supply --verus')
    with tempfile.TemporaryDirectory(prefix='attempt-observer-bridge-') as temp:
        result=verify(Path(temp),args.verus.resolve())
    print(json.dumps(result,sort_keys=True,indent=2))
