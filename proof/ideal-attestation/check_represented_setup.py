#!/usr/bin/env python3
"""Verify the full finite application with occurrence-independent setup tables."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

import check_setup_population as base

prior, HERE, ROOT = base.prior, base.HERE, base.ROOT
PARENT = HERE/'setup_population_evidence.json'
PIN = '8d82326c7ded9268fd7b8267d20bf70bf56462a01bf1a0c0537401ecde24a581'
ROWS, ARM, WHOLE = (HERE/f'represented_setup_{s}.rs' for s in ('rows','application','complete'))


def parents(v):
    base.parents(v)
    sha=prior.retained.sha
    if sha(PARENT)!=PIN:
        raise ValueError('different setup coupling')
    p=base.seq.read(PARENT)
    for path,digest in (p['parents_sha256'] | p['inputs_sha256']).items():
        if sha(ROOT/path)!=digest:raise ValueError('different setup parent input '+path)
    for name,digest in p['tools_sha256'].items():
        if sha(v.parent/name)!=digest:raise ValueError('different verification tool '+name)
    return p


def preserved():
    anchor='pub proof fn complete<'
    before=base.WHOLE.read_text().split(anchor)[1];after=WHOLE.read_text().split(anchor)[1]
    after=after.replace('lw:Witness<V,P>,rw:Witness<V,Q>','lw:Witness<S,V,P>,rw:Witness<S,V,Q>')
    lo=before.index('            &&& forall|i:int|0<=i<xs.len()');hi=before.index('            &&& sufficient',lo)
    after=after.replace('            &&& word_check(lw,lo.h.rounds) && word_check(rw,hi.h.rounds)\n',before[lo:hi])
    for arm in ('lw,p,dev,lo,xs','rw,p,reference,hi,ys'):
        params='P,Machine,D' if arm.startswith('lw') else 'Q,Machine,E'
        after=after.replace(f'        capacity::<S,V,I,M,U,A,B,F,{params}>({arm});\n','')
    if after!=before:raise ValueError('changed signed transfer outside represented setup and transported word capacity')
    return hashlib.sha256((anchor+before).encode()).hexdigest()


def stage(bundle):
    preserved();entry=base.stage(bundle)
    if prior.joint.staged_sources(bundle/'measured')!=base.seq.read(PARENT)['staged_experiment_sha256']:
        raise ValueError('different frozen setup stage')
    with entry.open('a') as out:
        for p in (ROWS,ARM,WHOLE):
            shutil.copyfile(p,entry.with_name(p.name))
            out.write(f'\ninclude!("{p.name}");\n')
    return entry


CASES=(
    (ROWS,'represented_rows','decompose','replace_atom_mass_with_support',
     'xs.last().0==key{xs.last().1}', 'xs.last().0==key{1nat}'),
    (ARM,'represented_setup','source_projections','discard_chronological_attempts',
     'Signature{attempts,end,history:z.0','Signature{attempts:Seq::empty(),end,history:z.0'),
    (ARM,'represented_setup','source_projections','forget_stop_reason',
     'Signature{attempts,end,history:z.0','Signature{attempts,end:setup::End::Limit,history:z.0'),
    (ARM,'represented_setup','factors','mask_an_open_residual',
     'if strict || gate(z.0){Some((z.1,z.2))}', 'if strict{Some((z.1,z.2))}'),
    (ARM,'represented_setup','exact','ignore_strict_closed_residuals',
     'if strict || gate(z.0){Some((z.1,z.2))}', 'if gate(z.0){Some((z.1,z.2))}'),
    (ARM,'represented_setup','right_law','skip_measured_histogram',
     'pushforward(p.actual(own),|e:End<S,V>|endpoint(from_device(e))),','pushforward(w.right,|k:Signature<V,P::State>|endpoint(k)),'),
    (ARM,'represented_setup','right_law','allow_inconsistent_measured_decoder',
     'w.right[i].0==decoded(endpoint(w.right[i].0),p.handoff,w.decode,w.reason)','true'),
    (ARM,'represented_setup','observed','substitute_the_draw_table',
     '&&& rows::histogram(pushforward(actual::records(xs,w.runs),from_run),w.left)',
     '&&& rows::histogram(w.left,w.left)'),
    (ARM,'represented_setup','compare','ignore_open_snapshot_and_words',
     'self.history==other.history && self.residual==other.residual','self.history==other.history'),
    (ARM,'represented_setup','capacity','short_open_word_stack',
     'self.residual.unwrap().1.words.len()>=rounds','self.residual.unwrap().1.words.len()+1>=rounds'),
    (WHOLE,'represented_setup_complete','complete','drop_right_setup_charge',
     'else{epsilon(w,reported(cap.counts,cap.nums),cap.den)+lc+rc}',
     'else{epsilon(w,reported(cap.counts,cap.nums),cap.den)+lc}'),
)

def controls(w,v,entry):
    out={}
    for src,mod,func,name,old,new in CASES:
        path=entry.with_name(src.name);original=path.read_text()
        if original.count(old)!=1:raise ValueError('ambiguous control '+name)
        path.write_text(original.replace(old,new))
        try:code,log=prior.joint.private.cp.capture([*prior.flags(w,v),'--verify-only-module',mod,
                        '--verify-function','*'+func,entry],w,ok=False)
        finally:path.write_text(original)
        fail=re.search(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied)$',log,re.M)
        if not code or not fail or src.name+':' not in log or not re.search(
                r'^verification results:: \d+ verified, [1-9]\d* errors?',log,re.M) or re.search(
                r'error\[E|resource limit|rlimit|timed? ?out|timeout|internal error',log,re.I):
            raise ValueError('invalid control '+name+'\n'+log)
        out[name]=fail[1]
    return out


def finish(w,v,counts,driver,n,neg,bundle):
    parent=parents(v);sha=prior.retained.sha
    if counts!=parent['strict_addressed_prerequisites'] or driver!=parent['strict_extended_query_driver']:
        raise ValueError('different fresh strict dependencies')
    if sha(w/'multi_query_driver.rs')!=parent['staged_query_driver_sha256']:
        raise ValueError('different retained query driver')
    staged=prior.joint.staged_sources(bundle/'measured')
    inputs=(Path(__file__).resolve(),Path(base.__file__),ROWS,ARM,WHOLE)
    for p in (ROWS,ARM,WHOLE):
        if sha(p)!=staged[str(p.relative_to(ROOT))]:raise ValueError('changed verified article '+p.name)
    return dict(parents_sha256={str(PARENT.relative_to(ROOT)):PIN},inputs_sha256={str(p.relative_to(ROOT)):sha(p) for p in inputs},
                tools_sha256=parent['tools_sha256'],strict_addressed_prerequisites=counts,strict_extended_query_driver=driver,
                strict_joined_article=n,staged_query_driver_sha256=parent['staged_query_driver_sha256'],
                selected_game_sha256=parent['selected_game_sha256'],staged_experiment_sha256=staged,
                signed_field_order=parent['signed_field_order'],restored_signed_theorem_sha256=preserved(),
                semantic_controls=neg)

def verify(w,v):
    parents(v);counts=prior.joint.dependencies(w,v);driver=base.seq.setup.driver(w,v)
    bundle=w/'represented';entry=stage(bundle)
    n=prior.joint.private.cp.strict([*prior.flags(w,v),'--no-cheating','--compile','--out-dir',w,entry],w)
    return finish(w,v,counts,driver,n,controls(w,v,entry),bundle)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    args=parser.parse_args()
    if not args.verus:parser.error('supply --verus or ZDR_VERUS')
    with tempfile.TemporaryDirectory(prefix='represented-setup-') as d:
        print(json.dumps(verify(Path(d),args.verus.resolve()),indent=2,sort_keys=True))
