#!/usr/bin/env python3
"""Price the checked signing registry's query budgets, reduction times and event probability."""
import argparse
import ast
from collections import Counter
from copy import deepcopy
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
import json
from math import prod
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0,str(HERE.parent/'noise-packets'))
from packet_runtime_envelope import split
from packet_advantage_inputs import ratio, digest

GAME = 'proof/certified-signing-game/evidence.json'
SOURCE = 'proof/offer-verifier-queries/evidence.json'
LIMITS = 'proof/offer-verifier-budget/evidence.json'
REDUCTION = 'proof/offer-signing-reduction/evidence.json'
OBSERVER = 'proof/receipt-owner-advantage/evidence.json'
PINS = {
    GAME:'c648880745b0fc772899801cbb1e341ecba60dd182dc455cd407e12d377980ec',
    SOURCE:'9d3fcedc295a56ba2e5d2d1cee3207a3bdd574ea67080352af2d5770357582b1',
    LIMITS:'c3c96cee7ffb9c467198aa5d7c8441084f33d747fef61908754bb24611a44793',
    REDUCTION:'08108b83dfca01596da2e7d672fc4d69be42e830fa69dad3ad3044f18f371f0a',
    OBSERVER:'7bf1b71ca176dbe237dae592823929c302c8f6aba8add20bbd26f9cfc7aa067e',
}
PACKET_SOURCES = {
    'proof/noise-packets/packet_runtime_envelope.py':'39f0fa472bf5ae2fc870470b4f69579c6580a3a41897a192080bfdb25d6e6ea6',
    'proof/noise-packets/packet_advantage_inputs.py':'f3cd65acc75ea5a3fe526c00389801ce794cca527c37eeb0e1833609cd48d764',
    'proof/noise-packets/query_resources.py':'d30425a43cae27947b081c1789b95a7fbdce7ed1fff66923d5d713aac3a8092a',
}
SCHEMA = 'fv-zdr-signing-registry-budget-v1'
RESOURCES = ('handle_issue_caps','total_sign_cap','started_attempts','other_verifies',
             'sign_raw_bytes','other_raw_bytes','other_signature_bytes')
CALLS = {'hash_3':'Psha384(time_3)','hash_2':'Psha384(time_2)',
         'sign_1':'Psign(time_1, Nissue)','key_collision':'Pkeycoll'}
OPERATIONS = ('adversary','hash_sign','hash_verify','equal_raw','verify_index','check','sign_r','skgen','pkgen')


def fields(obj, names, label):
    if not isinstance(obj,dict) or set(obj)!=set(names):
        raise ValueError(f'{label} requires '+', '.join(names))


def nat(x, label):
    if type(x) is not int or x<0:
        raise ValueError(label+' must be a nonnegative integer')
    return x


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def selected():
    receipts = {}
    for path,h in {**PINS,**PACKET_SOURCES}.items():
        if sha(ROOT/path)!=h:
            raise ValueError('different selected input '+path)
        if path in PINS:
            receipts[path] = json.loads((ROOT/path).read_bytes())
    game = receipts[GAME]['games']['registry']
    if receipts[REDUCTION]['registry']!=game:
        raise ValueError('source reduction does not select the same complete query')
    for name in ('registry.cv','pki.cvl'):
        path='proof/certified-signing-game/'+name
        if sha(ROOT/path)!=receipts[GAME]['inputs_sha256'][path]:
            raise ValueError('changed registry game source '+path)
    if receipts[SOURCE]['parents_sha256'][LIMITS]!=PINS[LIMITS]:
        raise ValueError('verifier cost theorem does not match the source observer')
    return game,receipts[LIMITS]


@lru_cache(maxsize=None)
def polynomial(coefficient):
    """Return the exact polynomial in K-1, I-1, V-1 and Q on the padded domain."""
    tree=ast.parse(coefficient.replace('#sign_raw','Q').replace('^','**'),mode='eval')
    def expand(node):
        if isinstance(node,ast.Constant) and type(node.value) is int and node.value>=0:
            return {():node.value}
        if isinstance(node,ast.Name) and node.id in ('Nkey','Nissue','Nverify','Q'):
            return {(node.id,):1, ():int(node.id!='Q')}
        if isinstance(node,ast.BinOp):
            a,b=expand(node.left),expand(node.right)
            if isinstance(node.op,ast.Pow) and isinstance(node.right,ast.Constant) and node.right.value==2:
                b=a
            elif isinstance(node.op,(ast.Add,ast.Sub)):
                total=Counter(a)
                if isinstance(node.op,ast.Add):
                    total.update(b)
                else:
                    total.subtract(b)
                return dict(total)
            elif not isinstance(node.op,ast.Mult):
                raise ValueError('unsupported coefficient '+coefficient)
            total=Counter()
            for x,m in a.items():
                for y,n in b.items():
                    total[tuple(sorted(x+y))]+=m*n
            return dict(total)
        raise ValueError('unknown resource in '+coefficient)
    terms={k:v for k,v in expand(tree.body).items() if v}
    if any(v<0 for v in terms.values()):
        raise ValueError('unsigned resource substitution does not bound '+coefficient)
    return terms


def number(poly,counts):
    offsets={k:counts[k]-1 for k in ('Nkey','Nissue','Nverify')}
    offsets['Q']=counts['#sign_raw']
    return sum(coef*prod(offsets[var] for var in variables) for variables,coef in poly.items())


def weighted(expression,atoms):
    terms=[]
    for term in split(expression,' + '):
        pieces=split(term,' * ')
        operation=atoms.get(pieces[-1])
        if operation is None:
            raise ValueError('unrecognized signed operation '+pieces[-1])
        coefficient=' * '.join(pieces[:-1]) or '1'
        terms.append((polynomial(coefficient),operation))
    return terms


def aliases(game):
    definitions=game['time_definitions']
    fields(definitions,('time_1','time_2','time_3'),'registry runtimes')
    result={}
    for alias,g,signature in [('time_1',9,'sig0'),('time_2',10,'si'),('time_3',12,'sig0')]:
        size=lambda name:f'maxlength(game {g}: {name})'
        atom={'time':'adversary','time(([1,Nverify]))':'verify_index',
              f'time(H, {size("raw")})':'hash_sign',f'time(H, {size("raw0")})':'hash_verify',
              f'time(= bitstring, {size("raw")}, {size("raw0")})':'equal_raw',
              f'time(check, {size(signature)})':'check',
              **{f'time({n})':n for n in ('sign_r','skgen','pkgen')}}
        expression=definitions[alias]
        if g in (10,12):
            prefix=f'time + time(game {g}) = '
            if not expression.startswith(prefix+'time + '):
                raise ValueError('changed expanded runtime alias')
            expression=expression[len(prefix):]
        result[alias]=weighted(expression,atom)
    return result


def domain(resources):
    game,limits=selected()
    fields(resources,RESOURCES,'registry resources')
    handles=resources['handle_issue_caps']
    if not isinstance(handles,list):
        raise ValueError('handle_issue_caps must list per-enrollment channel caps')
    for cap in handles:
        nat(cap,'per-handle count')
    for key in RESOURCES[2:]:
        nat(resources[key],key)
    all_sign=sum(handles)
    global_cap=resources['total_sign_cap']
    if global_cap is not None:
        all_sign=min(all_sign,nat(global_cap,'total sign_raw count'))
    application=limits['maximum_checks_per_started_attempt']*resources['started_attempts']
    total=application+resources['other_verifies']
    nverify=max(1,total)
    counts={'Nkey':max(1,len(handles)),'Nissue':max([1,*handles]),'Nverify':nverify,'#sign_raw':all_sign}
    sources={'application_verifies':application,'all_verifies':total,
             'application_verifier_raw_bytes':max(limits['maximum_cose_input_bytes'],limits['maximum_certificate_input_bytes']),
             'application_verifier_signature_bytes':96,
             'application_verifier_total_raw_bytes':limits['maximum_signed_input_bytes_per_attempt']*resources['started_attempts']}
    raw=resources['sign_raw_bytes']
    raw0=max(sources['application_verifier_raw_bytes'],resources['other_raw_bytes'])
    sig0=max(96,resources['other_signature_bytes'])
    arguments={'adversary':[],'hash_sign':[raw],'hash_verify':[raw0],'equal_raw':[raw,raw0],
               'verify_index':[nverify],'check':[sig0],'sign_r':[],'skgen':[],'pkgen':[]}
    return {'schema':SCHEMA,'resources':deepcopy(resources),'counts':counts,'source':sources,
            'operation_arguments_upper':arguments,'game_model_sha256':game['model_sha256'],
            'query_and_aliases_sha256':digest(game),'source_receipt_sha256':PINS[SOURCE]}


def template(resources):
    return {'domain':domain(resources),'operation_cost_upper':dict.fromkeys(OPERATIONS),
            'primitive_certificates':{name:{'upper':None,**({'through_time':None} if name!='key_collision' else {}),
                                       **({'through_queries':None} if name=='sign_1' else {})} for name in CALLS}}


def runtime(document):
    fields(document,('domain','operation_cost_upper','primitive_certificates'),'calculator input')
    original=document['domain']
    if not isinstance(original,dict) or 'resources' not in original:
        raise ValueError('missing signed resource domain')
    chosen=domain(original['resources'])
    if digest(chosen)!=digest(original):
        raise ValueError('resource counts, sizes, or selected proof differ from checked specialization')
    fees=document['operation_cost_upper']
    fields(fees,OPERATIONS,'operation costs')
    fees={name:ratio(s) for name,s in fees.items()}
    game,_=selected()
    times={alias:sum((number(p,chosen['counts'])*fees[name] for p,name in terms),Fraction())
           for alias,terms in aliases(game).items()}
    return chosen,game,times


def requirements(document):
    """Return the numeric primitive arguments produced by the supplied operation prices."""
    chosen,_,times=runtime(document)
    return {'hash_3':{'through_time':str(times['time_3'])},'hash_2':{'through_time':str(times['time_2'])},
            'sign_1':{'through_time':str(times['time_1']),'through_queries':chosen['counts']['Nissue']},
            'key_collision':{}}


def evaluate(document):
    chosen,game,times=runtime(document)
    certificates=document['primitive_certificates']
    fields(certificates,CALLS,'primitive certificates')
    prices={}
    for name,expression in CALLS.items():
        t=None if name=='key_collision' else times['time_'+name[-1]]
        cert=certificates[name]
        fields(cert,['upper']+(['through_time'] if t is not None else [])+
               (['through_queries'] if name=='sign_1' else []),expression)
        prices[name]=ratio(cert['upper'])
        if prices[name]>1:
            raise ValueError(expression+' requires a probability in [0,1]')
        if t is not None and ratio(cert['through_time'])<t:
            raise ValueError('certificate does not cover runtime '+expression)
        if name=='sign_1' and nat(cert['through_queries'],'UF-CMA query coverage')<chosen['counts']['Nissue']:
            raise ValueError('signature certificate does not cover per-handle issuance')
    counts=chosen['counts']
    charges={}
    for p,call in weighted(game['bound'],{v:k for k,v in CALLS.items()}):
        charges[call]=charges.get(call,Fraction())+number(p,counts)*prices[call]
    if set(charges)!=set(CALLS):
        raise ValueError('missing signed primitive term')
    bound=sum(charges.values(),Fraction())
    return {'assumptions_sha256':digest(document),'domain':chosen,'runtime_upper':{k:str(v) for k,v in times.items()},
            'primitive_charges_upper':{k:str(x) for k,x in charges.items()},'signed_sum_upper':str(bound),
            'registry_probability_upper':str(min(bound,1))}


def receipt_bound(document, weights):
    """Conditional specialization of the original finite receipt-observer bound."""
    names=('source_weight','registry_weight','other_first_mass','scaled_projection_excess')
    fields(weights,names,'receipt observer weights')
    w,v,c,delta=(nat(weights[n],n) for n in names)
    if min(w,v)==0 or c>w or delta>w*v:
        raise ValueError('receipt theorem requires positive totals and feasible masses')
    report=evaluate(document)
    p=Fraction(report['registry_probability_upper'])
    g=(v*p).__floor__()
    cap=min(w,(c*v+g*w+delta)//v)
    return {'registry':report,'weights':dict(weights),'observer_receipt_sha256':PINS[OBSERVER],
            'independent_registry_bad_tickets_upper':g,'absolute_receipt_gap_tickets_upper':cap,
            'absolute_receipt_probability_gap_upper':str(Fraction(cap,w))}


def read_json(path):
    def unique(pairs):
        obj=dict(pairs)
        if len(obj)!=len(pairs):
            raise ValueError('duplicate JSON key')
        return obj
    return json.loads(path.read_bytes(),object_pairs_hook=unique)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    modes=parser.add_subparsers(dest='mode',required=True)
    for mode in ('template','requirements','evaluate','receipt'):
        p=modes.add_parser(mode)
        p.add_argument('input',type=Path)
        if mode=='receipt':
            p.add_argument('weights',type=Path)
    args=parser.parse_args()
    try:
        data=read_json(args.input)
        if args.mode=='receipt':
            out=receipt_bound(data,read_json(args.weights))
        else:
            out={'template':template,'requirements':requirements,'evaluate':evaluate}[args.mode](data)
    except (ValueError,OSError) as error:
        parser.exit(1,str(error)+'\n')
    print(json.dumps(out,indent=2,sort_keys=True))
