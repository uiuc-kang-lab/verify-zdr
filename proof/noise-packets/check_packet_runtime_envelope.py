#!/usr/bin/env python3
"""Replay the signed time-alias coefficient and interval proofs."""
import argparse
import ast
from fractions import Fraction
import json
import os
from pathlib import Path
import re
import tempfile

import packet_runtime_envelope as model
from check_executable_observer import capture, sha, strict

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
ARTICLE = HERE / 'packet_runtime_envelope.rs'
PARENT = HERE / 'packet_advantage_bound_evidence.json'
PIN = '6b051f9173000e6a8e2baba35617d8eac1ab6ab0c89763d7741ddf399695b981'
RISK = model.risk


def monomial(owner, key):
    return '*'.join(f'{owner}.v{i}' for i in key) if key else '1int'


def normalized(owner, polynomial):
    return '(' + ' + '.join(f'({value}int)*({monomial(owner, key)})'
                            for key, value in sorted(polynomial.items())) + ')'


def printed(owner, source):
    source = RISK.resources.RESOURCE.sub(lambda m: f'{owner}.v{model.COUNTS.index(m[0])}', source)
    return re.sub(r'(\w+\.v\d+)\^2', r'(\1*\1)', source)


def generate(coefficients):
    """Compare the prover's printed coefficient with the evaluator's expanded form."""
    fields = ','.join(f'pub v{i}:int' for i in range(len(model.COUNTS)))
    below = ' && '.join(f'0<=a.v{i}<=b.v{i}' for i in range(len(model.COUNTS)))
    keys = {key[:length] for s in coefficients for key in model.coefficient(s)
            for length in range(2, len(key)+1)}
    prefixes = sorted(keys, key=lambda key: (len(key), key))
    products = ',\n'.join('0<='+monomial('a',key)+'<='+monomial('b',key) for key in prefixes)
    steps = []
    for key in prefixes:
        parts = (monomial('a',key[:-1]), monomial('a',key[-1:]),
                 monomial('b',key[:-1]), monomial('b',key[-1:]))
        steps.append('product_order('+','.join(parts)+');')
    body = ['use vstd::prelude::*;', 'verus! {', 'pub struct Counts {'+fields+'}',
            'pub open spec fn below(a:Counts,b:Counts)->bool { '+below+' }',
            '''proof fn product_order(x:int,y:int,u:int,v:int)
                requires 0<=x<=u,0<=y<=v,
                ensures 0<=x*y<=u*v,
                { assert(0<=x*y<=u*v) by(nonlinear_arith) requires 0<=x<=u,0<=y<=v; }''',
            'proof fn products(a:Counts,b:Counts) requires below(a,b), ensures '+products+', {',
            *steps, '}']
    for i, source in enumerate(coefficients):
        lo, hi = (printed(owner,source) for owner in ('a','b'))
        low, high = (normalized(owner,model.coefficient(source)) for owner in ('a','b'))
        body.extend([f'pub proof fn coefficient_{i}(a:Counts,b:Counts) requires below(a,b),',
                     f'ensures ({lo})=={low}, ({hi})=={high}, ({lo})<={high}, {{ products(a,b);',
                     f'assert(({lo})=={low}) by(nonlinear_arith);',
                     f'assert(({hi})=={high}) by(nonlinear_arith);', '}'])
    return '\n'.join(body + ['}', ''])


def direct(source, counts, prices):
    """Independent concrete evaluation of the published RHS for regression fixtures."""
    text = source.split(' = ')[-1]
    chunks = []
    start = 0
    while match := re.search(r'\btime\(', text[start:]):
        pos = start + match.start()
        chunks.append(text[start:pos])
        end = start + match.end()
        depth = 1
        while depth:
            depth += (text[end] == '(') - (text[end] == ')')
            end += 1
        chunks.append(str(prices[text[pos:end]]))
        start = end
    value = ''.join(chunks)+text[start:]
    value = re.sub(r'\btime\b', str(prices['time']), value)
    value = RISK.resources.RESOURCE.sub(lambda m:str(counts[m[0]]),value)
    tree = ast.parse(value.replace('^','**'),mode='eval').body

    def calculate(node):
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return Fraction(node.value)
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == 'max' and len(node.args)==2:
            return max(calculate(node.args[0]), calculate(node.args[1]))
        if isinstance(node, ast.BinOp):
            a,b = calculate(node.left),calculate(node.right)
            if isinstance(node.op,ast.Add): return a+b
            if isinstance(node.op,ast.Sub): return a-b
            if isinstance(node.op,ast.Mult): return a*b
            if isinstance(node.op,ast.Div): return a/b
            if isinstance(node.op,ast.Pow) and b==2: return a*a
        raise ValueError('unsupported direct-replay node')
    return calculate(tree)


def fixtures(packet):
    samples = []
    for e,c,k in ((0,4,None),(1,0,0),(1,1,2),(4,7,3)):
        doc = model.template(e,c,k)
        limits = doc['domain']['outer_resource_caps']
        prices = {name:Fraction(i % 11 + 1, 3) for i,name in enumerate(sorted(doc['operation_cost']))}
        doc['operation_cost'] = {name:{'lower':str(v),'upper':str(v)} for name,v in prices.items()}
        found = model.evaluate(doc)['runtime_upper']
        for name, definition in packet['time_aliases'].items():
            expected = max(0,direct(definition,limits,prices))
            if Fraction(found[name]) != expected:
                raise ValueError('point-cost replay differs for '+name)
        # Vary both actual counts and actual prices strictly inside the input box.
        for name,v in prices.items():
            doc['operation_cost'][name]={'lower':'0','upper':str(2*v)}
        bounds = model.evaluate(doc)['runtime_upper']
        actual = {name:value//2 if name.startswith('#') else value for name,value in limits.items()}
        for name, definition in packet['time_aliases'].items():
            if direct(definition,actual,prices)>Fraction(bounds[name]):
                raise ValueError('interval misses reachable point for '+name)
        samples.append({'epochs':e,'attempts':c,'commands':k,
                        'point_bounds_sha256':RISK.digest(found),'interval_bounds_sha256':RISK.digest(bounds)})
    return samples


def input_controls():
    from copy import deepcopy
    base = model.template(1, 2, 3, '4', '8')
    cases = {}
    for name, edit in (
        ('alter_query_cap', lambda doc: doc['domain']['outer_resource_caps'].update({'#c_init2resp_recv': 7})),
        ('discard_game_cost', lambda doc: doc['operation_cost'].pop('time')),
        ('inverted_interval', lambda doc: doc['operation_cost']['time'].update({'lower': '9'})),
        ('missing_estimate', lambda doc: doc['operation_cost']['time'].update({'upper': None})),
    ):
        changed = deepcopy(base)
        edit(changed)
        try:
            model.evaluate(changed)
        except ValueError as exc:
            cases[name] = str(exc)
        else:
            raise ValueError('accepted changed runtime input ' + name)
    return cases


def verify(verus, work):
    if sha(PARENT)!=PIN:
        raise ValueError('different packet bound')
    parent = json.loads(PARENT.read_bytes())
    packet = RISK.resources.underlying()
    if packet['game_sha256'] != parent['packet']['game_sha256'] or len(packet['time_aliases'])!=parent['packet']['time_aliases']:
        raise ValueError('different packet-game resource domain')
    for name,digest in parent['tools_sha256'].items():
        if sha(verus.parent / name)!=digest:
            raise ValueError('different verifier '+name)
    _, aliases = model.domain(1,1,None)
    coefficients=sorted({s for terms in aliases.values() for s,_ in terms})
    generated=work/'packet_time_coefficients.rs'
    generated.write_text(generate(coefficients))
    flags=[verus,'--crate-type','lib','--triggers-mode','silent','--num-threads','1']
    generic = strict([*flags,'--no-cheating',ARTICLE],work)
    checked = strict([*flags,'--no-cheating',generated],work)
    generated_pin=sha(generated)
    mutated=work/ARTICLE.name
    controls={}
    for target, function, label, old, new in (
        (ARTICLE,'price','price_a_negative_cap_at_upper','else { (cap as real)*r.low }','else { (cap as real)*r.high }'),
        (ARTICLE,'runtime','omit_cost_of_final_operation','allowance(charges.drop_last())+upper(c.cap,c.range)','allowance(charges.drop_last())'),
        (ARTICLE,'max_range','sum_both_lower_branches','low: larger(a.low,b.low)','low: a.low+b.low'),
        (generated,None,'lose_constant_subtraction',None,None)):
        source=target.read_text()
        if target==generated:
            s=next(c for c in coefficients if ' - 3' in c)
            function='coefficient_'+str(coefficients.index(s))
            old=f'ensures ({printed("a",s)})=={normalized("a",model.coefficient(s))},'
            new=old.replace(' - 3',' + 3',1)
        if source.count(old)!=1 or old==new:
            raise ValueError('ambiguous control '+label)
        mutated.write_text(source.replace(old,new))
        rc,log=capture([*flags,'--verify-root','--verify-function',function,mutated],work,ok=False)
        err=re.search(r'^error: (assertion failed|postcondition not satisfied)$',log,re.M)
        if not rc or not err or not re.search(r'verification results:: \d+ verified, [1-9]\d* errors?',log) or re.search(r'error\[E|rlimit|timeout|internal error',log,re.I):
            raise ValueError('expected semantic failure: '+label+'\n'+log)
        controls[label]=err[1]
    files=[Path(__file__).resolve(),ARTICLE,Path(model.__file__),Path(RISK.__file__),Path(RISK.resources.__file__)]
    return {'parents_sha256':{str(PARENT.relative_to(ROOT)):PIN},'inputs_sha256':{str(p.relative_to(ROOT)):sha(p) for p in files},
            'game_sha256':packet['game_sha256'],'time_aliases_sha256':RISK.digest(packet['time_aliases']),
            'tools_sha256':parent['tools_sha256'],'alias_count':len(aliases),'summands':sum(map(len,aliases.values())),
            'distinct_operation_costs':len(model.template(1,1,None)['operation_cost']),
            'coefficient_forms':len(coefficients),'generated_sha256':generated_pin,
            'input_controls':input_controls(),
            'strict_interval_proof':generic,'strict_generated_proof':checked,'semantic_controls':controls,
            'exact_and_interval_fixtures':fixtures(packet)}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verus',type=Path,default=os.getenv('ZDR_VERUS'))
    args=parser.parse_args()
    if not args.verus: parser.error('source scripts/env.sh or pass --verus')
    with tempfile.TemporaryDirectory(prefix='packet-time-cost-') as t:
        print(json.dumps(verify(args.verus.resolve(),Path(t)),sort_keys=True,indent=2))
