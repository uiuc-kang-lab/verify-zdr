"""Join a signed-input resource lemma to the original source observer."""
import json
from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
QUERIES = HERE.parent/'offer-verifier-queries'


def verify(verus, work, controls=True):
    sys.path.insert(0,str(QUERIES))
    import erasure
    offer = runpy.run_path(str(HERE.parent/'offer-qualification/check.py'))
    history = runpy.run_path(str(HERE.parent/'offer-signing-history/check.py'))
    recorded = json.loads((QUERIES/'evidence.json').read_bytes())
    base = json.loads((HERE.parent/'offer-qualification/evidence.json').read_bytes())
    for name,h in base['tools_sha256'].items():
        if offer['sha'](verus.parent/name)!=h:
            raise ValueError('different verifier '+name)
    lib = offer['stage'](work)
    for name,h in base['staged_boundary_sha256'].items():
        if offer['sha'](lib.parent/name)!=h:
            raise ValueError('different staged source '+name)
    modules = {**history['MODULES'],'signing_registry':HERE.parent/'offer-signing-reduction/registry.rs',
               'offer_query_budget':HERE.parent/'offer-verifier-budget/budget.rs',
               'offer_verifier_queries':QUERIES/'queries.rs','verifier_query_bounds':QUERIES/'bounds.rs'}
    for name,file in modules.items():
        shutil.copyfile(file,lib.with_name(name+'.rs'))
        with lib.open('a') as stream:
            stream.write(f'\npub mod {name};\n')
    for name,(extra,_) in erasure.COPIES.items():
        with lib.with_name(name+'.rs').open('a') as stream:
            stream.write('\n'+(QUERIES/extra).read_text())
    for name,h in recorded['staged_modules_sha256'].items():
        if offer['sha'](lib.with_name(name+'.rs'))!=h:
            raise ValueError('different observed module '+name)
    article = lib.with_name('verifier_query_bounds.rs')
    parent = article.read_bytes()
    extra = (HERE/'budget.rs').read_bytes()
    article.write_bytes(parent+extra)
    if article.read_bytes()[:-len(extra)]!=parent:
        raise ValueError('changed source under appended corollary')
    args = [verus,'--crate-type','lib','--num-threads','1','--rlimit','60','--triggers-mode','silent']
    count = offer['strict']([*args,'--no-cheating',lib],work)
    rejected = []
    if controls:
        for name,old,new,fn in (
            ('exclude unrelated checks','es.len()+direct.len()<=17*started+extra','es.len()+direct.len()<=17*started','registry_verifier_budget'),
            ('underprice normalized signature','es[j].query.check.signature.len()==96','es[j].query.check.signature.len()==95','registry_verifier_budget'),
            ('collapse all handle budgets','ensures handles.len()<=sum_caps(caps),','ensures handles.len()<=nissue,','signing_channels'),
        ):
            if old.encode() not in extra:
                raise ValueError('missing control anchor')
            article.write_bytes(parent+extra.replace(old.encode(),new.encode(),1))
            rc,log = offer['capture']([*args,'--verify-only-module','verifier_query_bounds','--verify-function','*'+fn,lib],work,ok=False)
            article.write_bytes(parent+extra)
            if not rc or 'postcondition not satisfied' not in log or 'verifier_query_bounds.rs:' not in log or any(t in log for t in ('rlimit exceeded','timed out','error[E')):
                raise ValueError('wrong result for '+name+'\n'+log)
            rejected.append(name)
    return {'strict_verus_obligations':count,'source_controls':rejected,
            'restored_verifier_query_bounds_sha256':recorded['staged_modules_sha256']['verifier_query_bounds']}
