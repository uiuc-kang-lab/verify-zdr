#!/usr/bin/env python3
"""Replay the signed registry result, source corollaries, and exact-price controls."""
import argparse
from copy import deepcopy
import json
import os
from pathlib import Path
import runpy
import tempfile

import calculator as c
import source

HERE,ROOT=c.HERE,c.ROOT


def require(condition,message):
    if not condition:
        raise ValueError(message)


def check_game(work,tool,library):
    parent=runpy.run_path(str(HERE.parent/'certified-signing-game/check.py'))
    pinned=c.selected()[0]
    require(c.sha(tool)==parent['BINARY_SHA'] and c.sha(library)==parent['LIB_SHA'],'different CryptoVerif toolchain')
    text=parent['model']('registry')
    log=parent['run'](tool,library,work,'registry',text)
    require(parent['check_result']('registry',text,log)==pinned,'different registry query, times or transcript')
    for g,stop in ((9,10),(10,11),(12,13)):
        game=log.split(f'Game {g} is\n',1)[1].split(f'Game {stop} is\n',1)[0]
        for fragment in ('foreach i <= Nkey do','enroll() :=','foreach i_1 <= Nissue do',
                         'sign_raw(raw: bitstring) :=','foreach i_2 <= Nverify do',
                         'check_raw(claimed: pkey, raw0: bitstring, sig0: signature) :='):
            require(game.count(fragment)==1,'changed game resource binding '+fragment)
        if g==10:
            require(game.count('si: signature <- sig0;')==1,'changed game-10 signature size provenance')
    return pinned['transcript_sha256']


def base_resources():
    return dict(handle_issue_caps=[2,0,4],total_sign_cap=5,started_attempts=2,other_verifies=3,
                sign_raw_bytes=20000,other_raw_bytes=25000,other_signature_bytes=144)


def example():
    doc=c.template(base_resources())
    doc['operation_cost_upper']={op:str(i)+'/7' for i,op in enumerate(c.OPERATIONS,1)}
    args=c.requirements(doc)
    rates={'hash_3':'1/10000','hash_2':'1/40000','sign_1':'1/30000','key_collision':'1/360000'}
    doc['primitive_certificates']={k:{**certificate,'upper':rates[k]} for k,certificate in args.items()}
    return doc


def coefficients(k,i,v,q):
    """Independent expansion in the order of the primitive operation prices."""
    return {'time_1':[1,q,v,v*i,v,v-1,(k-1)*i,k-1,k-1],
            'time_2':[1,q,v,v*i,v,v*(q+1),q,q,k+v*q+2*v*k],
            'time_3':[1,q,v,v*i,v,v*(i*k+1),q,q,k+v*i*k+v*k]}


def rejected(action,fragment):
    try:
        action()
    except ValueError as error:
        require(fragment in str(error),'unexpected rejection: '+str(error))
    else:
        raise ValueError('accepted invalid case: '+fragment)


def checks():
    doc=example()
    report=c.evaluate(doc)
    require(report['domain']['counts']=={'Nkey':3,'Nissue':4,'Nverify':37,'#sign_raw':5},'wrong channel mapping')
    require(report['runtime_upper']=={'time_1':'1205/7','time_2':'5996/7','time_3':'8882/7'},'wrong sample time')
    require(report['registry_probability_upper']=='13/40000','incorrect signed registry sum')
    quote=c.receipt_bound(doc,dict(source_weight=19,registry_weight=4000,other_first_mass=3,scaled_projection_excess=4011))
    require(quote['independent_registry_bad_tickets_upper']==1 and quote['absolute_receipt_gap_tickets_upper']==4
            and quote['absolute_receipt_probability_gap_upper']=='4/19','incorrect application ticket rounding')
    active=report['domain']['operation_arguments_upper']
    require(active['hash_sign']==[20000] and active['hash_verify']==[25000] and active['check']==[144]
            and active['equal_raw']==[20000,25000] and active['verify_index']==[37],'operation sizes changed')
    empty=base_resources()
    empty.update(handle_issue_caps=[],total_sign_cap=None,started_attempts=0,other_verifies=0,
                 other_raw_bytes=0,other_signature_bytes=0)
    empty_domain=c.domain(empty)
    require(empty_domain['counts']=={'Nkey':1,'Nissue':1,'Nverify':1,'#sign_raw':0}
            and empty_domain['source']['all_verifies']==0,'wrong empty replication padding')
    mixed=c.domain(dict(base_resources(),handle_issue_caps=[3,3,0],total_sign_cap=None))
    require(mixed['counts']['#sign_raw']==6 and mixed['counts']['Nkey']==3 and mixed['counts']['Nissue']==3,
            'enrollment and global issuance budgets conflated')
    require(mixed['source']['application_verifier_total_raw_bytes']==65362,'incorrect application input volume')
    capped=deepcopy(doc)
    for cert in capped['primitive_certificates'].values():
        cert['upper']='1'
    heavy=c.evaluate(capped)
    require(heavy['signed_sum_upper']=='41' and heavy['registry_probability_upper']=='1','probability clamp')
    huge=10**50
    require(c.domain(dict(empty,other_verifies=huge))['counts']['Nverify']==huge,'lost precision')
    game,_=c.selected()
    compiled=c.aliases(game)
    verified=0
    for k in (1,2,4):
        for i in (1,2,5):
            for v in (1,4,19):
                for q in sorted({0,1,k*i}):
                    counts={'Nkey':k,'Nissue':i,'Nverify':v,'#sign_raw':q}
                    for name,reference in coefficients(k,i,v,q).items():
                        original=[sum(c.number(p,counts) for p,n in compiled[name] if n==op) for op in c.OPERATIONS]
                        require(original==reference,'wrong disjoint operation contribution '+name)
                        verified+=len(original)
    failures=[]
    def negative(name,mutation,fragment):
        altered=deepcopy(doc)
        mutation(altered)
        rejected(lambda:c.evaluate(altered),fragment)
        failures.append(name)
    negative('replace all sign_raw submissions by maximum per handle',
             lambda d:d['domain']['counts'].update({'#sign_raw':4}),'resource counts')
    negative('discard additional registry verification calls',
             lambda d:d['domain']['counts'].update(Nverify=34),'resource counts')
    negative('charge a game-10 direct signature as 96 bytes',
             lambda d:d['domain']['operation_arguments_upper'].update(check=[96]),'resource counts')
    negative('truncate signing inputs to application verifier limit',
             lambda d:d['domain']['operation_arguments_upper'].update(hash_sign=[16297]),'resource counts')
    negative('sign certificate omits a per-handle query',
             lambda d:d['primitive_certificates']['sign_1'].update(through_queries=3),'per-handle')
    negative('smaller hash reduction runtime',
             lambda d:d['primitive_certificates']['hash_2'].update(through_time='5995/7'),'cover runtime')
    negative('reuse prices under a larger signature domain',
             lambda d:d['domain']['resources'].update(other_signature_bytes=256),'resource counts')
    negative('floating point price',lambda d:d['operation_cost_upper'].update(check=0.1),'fraction written as a string')
    negative('negative enrollment budget',lambda d:d['domain']['resources'].update(handle_issue_caps=[-1]),'nonnegative integer')
    negative('invalid key-collision probability',lambda d:d['primitive_certificates']['key_collision'].update(upper='2'),'in [0,1]')
    rejected(lambda:c.polynomial('Nkey - Nissue'),'unsigned resource')
    failures.append('nonmonotone signed resource polynomial')
    wrong=deepcopy(game)
    wrong['time_definitions']['time_2']=wrong['time_definitions']['time_2'].replace('game 10: si)','game 10: raw)')
    rejected(lambda:c.aliases(wrong),'unrecognized signed operation')
    failures.append('change Game 10 si to a signing input')
    rejected(lambda:c.receipt_bound(doc,dict(source_weight=0,registry_weight=1,other_first_mass=0,scaled_projection_excess=0)),
             'positive totals')
    failures.append('normalize zero-weight population')
    return {'operation_coefficient_comparisons':verified,'positive':{'caps':report['domain']['counts'],
            'runtime_upper':report['runtime_upper'],'synthetic_registry_probability_upper':report['registry_probability_upper'],
            'example_input_sha256':c.digest(doc),'receipt_gap_tickets':[4,19],
            'empty_horizon_counts':empty_domain['counts']},'rejected_calculator_controls':failures}


def verify(verus,tool,library):
    for path,h in c.PINS.items():
        require(c.sha(ROOT/path)==h,'changed parent '+path)
        for rel,h in json.loads((ROOT/path).read_bytes()).get('inputs_sha256',{}).items():
            require(c.sha(ROOT/rel)==h,'changed parent source '+rel)
    tests=checks()
    with tempfile.TemporaryDirectory(prefix='signing-registry-') as folder:
        work=Path(folder)
        transcript=check_game(work,tool,library)
        result=source.verify(verus.resolve(),work)
    files=[*sorted(HERE.glob('*.py')),HERE/'README.md',HERE/'budget.rs',
           HERE.parent/'offer-qualification/check.py',HERE.parent/'offer-signing-history/check.py',
           HERE.parent/'offer-verifier-queries/erasure.py']
    return {'schema':1,'parents_sha256':c.PINS,'inputs_sha256':{**c.PACKET_SOURCES,
            **{str(p.relative_to(ROOT)):c.sha(p) for p in files}},
            'registry_model_sha256':c.selected()[0]['model_sha256'],'registry_transcript_sha256':transcript,
            **result,**tests}


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    cli.add_argument('--cryptoverif',type=Path,default=ROOT/'.tools/formal/cryptoverif2.13/cryptoverif')
    cli.add_argument('--library',type=Path,default=ROOT/'.tools/formal/cryptoverif2.13/default.cvl')
    cli.add_argument('--example',action='store_true')
    args=cli.parse_args()
    if args.example:
        data=example()
    elif args.verus:
        data=verify(args.verus,args.cryptoverif.resolve(),args.library.resolve())
    else:
        cli.error('source scripts/env.sh or pass --verus')
    print(json.dumps(data,sort_keys=True,indent=2))
