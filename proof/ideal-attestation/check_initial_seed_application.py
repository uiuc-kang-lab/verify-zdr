#!/usr/bin/env python3
"""Join same-execution document export and the complete represented application."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

import check_recorded_setup_export as export
import check_represented_setup as represented

HERE, ROOT, prior = represented.HERE, represented.ROOT, represented.prior
CAPTURE = HERE/'recorded_setup_export_evidence.json'
REPRESENTED = HERE/'represented_setup_evidence.json'
PINS = {CAPTURE:'55a0b83f193db5d922f24024a9052edd2fe0f876032be13ff8d8e2ea8f14240f',
        REPRESENTED:'a6363fec7a0b4461ac6f11be7eb24f56daa0704bf35fb2b7c42f72184b053cb9'}
ARTICLE, WHOLE = (HERE/p for p in ('initial_seed_application.rs','initial_seed_application_complete.rs'))
REP_FILES = (represented.ROWS,represented.ARM,represented.WHOLE)
FILES = (ARTICLE,WHOLE)
flags = export.flags


def rel(path):
    return str(path.relative_to(ROOT))


def parents(v):
    represented.parents(v);export.parents(v)
    for path,pin in PINS.items():
        export.packet.checked(path,pin)
        rec=export.base.seq.read(path)
        for name,h in (rec['parents_sha256'] | rec['inputs_sha256']).items():export.packet.checked(ROOT/name,h)
        for name,h in rec['tools_sha256'].items():export.packet.checked(v.parent/name,h)
    return export.base.seq.read(REPRESENTED),export.base.seq.read(CAPTURE)


def restored(bundle,entry):
    rep=export.base.seq.read(REPRESENTED);capture=export.base.seq.read(CAPTURE)
    staged=prior.joint.staged_sources(bundle/'measured')
    key=rel(HERE/entry.name);driver=rel(HERE/'sequential_packet_driver.rs')
    def include(p):return f'\ninclude!("{p.name}");\n'
    def remove_once(src,needle):
        if src.count(needle)!=1:raise ValueError('unexpected staged include '+needle)
        return src.replace(needle,'',1)
    def hash_text(s):return hashlib.sha256(s.encode()).hexdigest()
    core=entry.read_text()
    for p in FILES:core=remove_once(core,include(p))
    source=dict(staged)
    for p in (*FILES,export.ARTICLE,export.LABEL):source.pop(rel(p))
    source[key]=hash_text(remove_once(core,include(export.ARTICLE)))
    label='\ninclude!("'+export.LABEL.name+'");\n'
    source[driver]=hash_text(remove_once(entry.with_name('sequential_packet_driver.rs').read_text(),label))
    if source!=rep['staged_experiment_sha256']:raise ValueError('failed to restore full represented application')
    for p in REP_FILES:core=remove_once(core,include(p))
    if hash_text(core)!=capture['staged_entry_sha256'] or staged[driver]!=capture['staged_sequential_driver_sha256']:
        raise ValueError('failed to restore same-execution capture')
    return {'represented_entry':source[key],'represented_query_driver_wrapper':source[driver],
            'capture_entry':hash_text(core),'capture_query_driver_wrapper':staged[driver]}


def stage(bundle):
    entry=export.stage(bundle)
    rec=export.base.seq.read(CAPTURE)
    export.packet.checked(entry,rec['staged_entry_sha256'])
    export.packet.checked(entry.with_name('sequential_packet_driver.rs'),rec['staged_sequential_driver_sha256'])
    with entry.open('a') as out:
        for p in (*REP_FILES,*FILES):
            shutil.copyfile(p,entry.with_name(p.name))
            out.write(f'\ninclude!("{p.name}");\n')
    restored(bundle,entry)
    return entry


CASES=(
    (ARTICLE,'initial_application','document_replay','forget_initial_word_stack',
     'pc::evolution(P::game(),i.seed,exp::packets(a)).0','pc::evolution(P::game(),Seed{inner:i.seed.inner,words:Seq::empty()},exp::packets(a)).0'),
    (ARTICLE,'initial_application','document_replay','restart_the_replayed_scheduler',
     'start:(i.visible.history,s,g)','start:(i.visible.history,Snapshot::empty(e,c),g)'),
    (ARTICLE,'initial_application','document_replay','ignore_public_packet_history',
     'pc::evolution(P::game(),i.seed,exp::packets(a)).0','pc::evolution(P::game(),i.seed,Seq::empty()).0'),
    (ARTICLE,'initial_application','draw','disconnect_initial_seed_of_provider',
     'r.seed()==Self::initial(*x) && exp::public_row', 'true && exp::public_row'),
    (ARTICLE,'initial_application','restore_capture','omit_occurrence_document_binding',
     '&&& exp::public_row::<V,O::Codec>(ds[i])==O::public(x)\n    })',
     '&&& true\n    })'),
    (ARTICLE,'initial_application','final_histogram','mask_open_final_state',
     'if strict || i.visible.handoff{Some((z.1,z.2))}', 'if strict{Some((z.1,z.2))}'),
    (ARTICLE,'initial_application','final_histogram','use_only_separate_initial_marginals',
     'rows::histogram(w.priors,pushforward(xs,|x:O::Entropy|input::<V,F,P,R,O>(x)))','rows::histogram(pushforward(w.priors,|i:Initial<V,P::State>|i.visible),pushforward(xs,|t:O::Entropy|O::public(t))) && rows::histogram(pushforward(w.priors,|i:Initial<V,P::State>|i.seed),pushforward(xs,|t:O::Entropy|O::initial(t)))'),
    (ARTICLE,'initial_application','remaining_capacity','skip_actual_setup_word_consumption',
     '>=exp::packets(w.priors[j].0.visible.transcript.attempts).len()+n','>=n'),
    (ARTICLE,'initial_application','added','lose_merged_occurrence_weight',
     'xs.last().1+m))}', 'm))}'),
    (ARTICLE,'initial_application','represented','drop_measured_endpoint_population',
     '&&& rows::histogram(pushforward(p.actual(own),|t:End<S,V>|rep::endpoint(from_device(t))),pushforward(w.right,|k:Signature<V,P::State>|rep::endpoint(k)))',
     '&&& true'),
    (WHOLE,'initial_seed_complete','complete','omit_right_initial_setup_charge',
     'else{epsilon(w,reported(cap.counts,cap.nums),cap.den)+lc+rc}','else{epsilon(w,reported(cap.counts,cap.nums),cap.den)+lc}'),
    (WHOLE,'initial_seed_complete','complete','omit_reverse_signed_packet_premise',
     '&& signed(no,yes,w,reported(r.counts,r.nums),r.den)','&& true'),
)


def controls(w,v,entry):
    out={}
    for src,module,func,name,old,new in CASES:
        path=entry.with_name(src.name);s=path.read_text()
        if s.count(old)!=1:raise ValueError('ambiguous mutation '+name)
        path.write_text(s.replace(old,new))
        try:
            code,log=export.packet.capture([*flags(w,v),'--verify-only-module',module,'--verify-function','*'+func,entry],w,ok=False)
        finally:path.write_text(s)
        failure=re.search(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied|invariant not satisfied at end of loop body)$',log,re.M)
        if not code or not failure or src.name+':' not in log or not re.search(
                r'^verification results:: \d+ verified, [1-9]\d* errors?',log,re.M) or re.search(
                r'error\[E|resource limit|rlimit|timed? ?out|timeout|internal error',log,re.I):
            raise ValueError('invalid semantic mutation '+name+'\n'+log)
        out[name]=failure[1]
    return out


def native(w,v):
    """Exercise the public collector, bound initializer collector and original retained suffix."""
    vectors=HERE/'initial_seed_application_vectors.rs'
    with tempfile.TemporaryDirectory(prefix="initial-seed-vectors-",dir=os.environ.get("ZDR_EXEC_TMP","/tmp")) as tmp:
        exe=Path(tmp)/"vectors"
        export.packet.capture(["rustc","--edition=2021","-C","opt-level=s","-C","strip=symbols","-L",f"dependency={w}",
            "-L",f"dependency={v.parent}","--extern",f"vstd={v.parent}/libvstd.rlib",
            "--extern",f"reached_packet_application={w}/librecorded_setup_export.rlib","--extern",f"query_driver={w}/libquery_driver.rlib",
            vectors,"-o",exe],w)
        _,log=export.packet.capture([exe],w)
    if log.strip()!="4 public source/initializer document comparisons, 8 retained suffix executions, 1 empty batch":
        raise ValueError("different source acquisition fixture: "+log)
    return {"source_vs_initializer_document_comparisons":4,"both_orientation_suffix_executions":8,
            "empty_collector":True,"same_document_with_distinct_initial_words":True,
            "public_outcomes":["two Ready contexts","issuer denial","silent forwarded Prologue"]}


def finish(w,v,counts,driver,n,neg,fixture,bundle):
    rep,cap=parents(v);sha=export.packet.sha
    if rep['tools_sha256']!=cap['tools_sha256']:raise ValueError('different tools')
    for parent in (rep,cap):
        if counts!=parent['strict_addressed_prerequisites'] or driver!=parent['strict_extended_query_driver'] or n<=parent['strict_joined_article']:
            raise ValueError('different jointly replayed graph')
        export.packet.checked(w/'multi_query_driver.rs',parent['staged_query_driver_sha256'])
    if rep['selected_game_sha256']!=cap['selected_game_sha256'] or fixture!=cap['public_fixture']:
        raise ValueError('different selected game or public capture fixture')
    inputs=(Path(__file__).resolve(),Path(represented.__file__),Path(export.__file__),HERE/'initial_seed_application_vectors.rs',HERE/'initial_seed_application.md',*FILES)
    sources=prior.joint.staged_sources(bundle/'measured')
    for p in (*FILES,*REP_FILES,export.ARTICLE,export.LABEL):
        if sources[rel(p)]!=sha(p):raise ValueError('different staged source '+p.name)
    entry=bundle/'measured'/rel(HERE/'header_public_groups.rs')
    return dict(parents_sha256={rel(p):h for p,h in PINS.items()},inputs_sha256={rel(p):sha(p) for p in inputs},
                tools_sha256=rep['tools_sha256'],strict_addressed_prerequisites=counts,strict_extended_query_driver=driver,
                strict_joined_article=n,staged_query_driver_sha256=rep['staged_query_driver_sha256'],
                selected_game_sha256=rep['selected_game_sha256'],staged_experiment_sha256=sources,
                restored_stages_sha256=restored(bundle,entry),signed_field_order=rep['signed_field_order'],
                semantic_controls=neg,public_fixture=fixture,initial_source_fixture=native(w,v))


def verify(w,v):
    parents(v);counts=prior.joint.dependencies(w,v);driver=represented.base.seq.setup.driver(w,v)
    bundle=w/'initial';entry=stage(bundle)
    n=export.packet.strict([*flags(w,v),'--no-cheating','--compile','--out-dir',w,entry],w)
    return finish(w,v,counts,driver,n,controls(w,v,entry),export.fixture(w,v),bundle)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    args=ap.parse_args()
    if not args.verus:ap.error('supply --verus or ZDR_VERUS')
    with tempfile.TemporaryDirectory(prefix='initial-seed-application-') as d:
        print(json.dumps(verify(Path(d),args.verus.resolve()),indent=2,sort_keys=True))
