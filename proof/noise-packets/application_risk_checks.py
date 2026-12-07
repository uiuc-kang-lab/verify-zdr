#!/usr/bin/env python3
"""Provide a reproducible synthetic input and regression checks for the joined risk theorem."""
import argparse
from copy import deepcopy
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys
import tempfile

import application_risk_calculator as calc

HERE=Path(__file__).resolve().parent

def toy():
    doc=calc.template(8,3,2,2,1)
    doc['prefix']={'total':10,'matched_open':5,'bad':1}
    doc['arms']={
        'left':{'setup':{'scale':3,'public_first':1,'residual':1},
                'rounds':[{'public':0,'private':1},{'public':2,'private':0}]},
        'right':{'setup':{'scale':4,'public_first':1,'residual':0},
                 'rounds':[{'public':0,'private':0},{'public':0,'private':1}]},
    }
    estimates=doc['packet']['primitive_upper']
    for family,v in estimates.items():
        if v is None:
            estimates[family]='1/113' if family=='P_enc' else '0'
    return doc


def zero_open(total,bad,rounds=2,width=1):
    return {'schema':calc.SCHEMA,'horizon':dict(epochs=8,attempts=3,setup_limit=2,suffix_rounds=rounds,bits_per_round=width),
            'prefix':dict(total=total,matched_open=0,bad=bad),'packet':None,'arms':None}


def throws(function, expected):
    try:
        function()
    except ValueError as e:
        if expected not in str(e):
            raise AssertionError('unexpected rejection: '+str(e)) from e
    else:
        raise AssertionError('expected rejection: '+expected)


def check():
    if not __debug__:
        raise ValueError('run the arithmetic checks with Python assertions enabled')
    doc=toy();ref=calc.evaluate(doc)
    assert ref['prefix']['matched_closed']==4 and ref['fair_suffix_tapes']==4 and ref['weight_per_arm']==40
    assert ref['arms']=={'left':{'setup_allowance':3,'suffix_allowance':4},'right':{'setup_allowance':1,'suffix_allowance':1}}
    packet=ref['packet']
    raw=Fraction(40*packet['outer_numerator'],packet['common_denominator'])
    assert 5<raw<6 and packet['game_gap_tickets_upper']==5
    assert ref['middle_global_tickets']==9 and ref['middle_on_matched_tickets']==13
    assert ref['absolute_gap_tickets_upper']==22 and ref['absolute_accept_probability_gap_upper']=='11/20'
    assert ref['oriented_guess_correct_tickets_upper']==62 and ref['oriented_guess_total_tickets']==80
    assert ref['fair_bit_guess_success_upper']=='31/40' and ref['fair_bit_guess_excess_over_half_upper']=='11/40'
    # A second arithmetic derivation explicitly expands every round to the final depth.
    def expanded(report,d):
        h=d['horizon'];n=h['suffix_rounds'];width=h['bits_per_round'];q=2**(n*width)
        prefix=d['prefix'];total=prefix['total'];m=prefix['matched_open'];b=prefix['bad']
        if not m:return b*q
        arms=d['arms']
        scores=[sum((x['public']+x['private'])*2**(width*(n-1-i)) for i,x in enumerate(a['rounds'])) for a in arms.values()]
        costs=[-(-((s['public_first']+s['residual'])*q)//s['scale']) for s in (a['setup'] for a in arms.values())]
        g=report['packet']['game_gap_tickets_upper']+sum(costs)
        return min(total*q,b*q+sum(scores)+min(m*q,g+b*q))
    assert expanded(ref,doc)==22

    def short_case(rounds,width):
        d=calc.template(8,3,2,rounds,width)
        d['prefix']={'total':7,'matched_open':7,'bad':0}
        d['packet']['primitive_upper']=deepcopy(doc['packet']['primitive_upper'])
        d['arms']={side:{'setup':{'scale':1,'public_first':0,'residual':0},
                         'rounds':[dict(public=0,private=0) for _ in range(rounds)]} for side in calc.ARMS}
        return d
    cases={}
    for title,d in [('zero_rounds',short_case(0,51)),('zero_width',short_case(3,0)),
                    ('all_closed',zero_open(12,0)),('bad_and_closed',zero_open(10,3)),
                    ('empty_population',zero_open(0,0)),('all_bad',zero_open(10,10))]:
        r=calc.evaluate(d)
        assert r['absolute_gap_tickets_upper']==expanded(r,d)
        if not r['weight_per_arm']:
            assert r['fair_bit_guess_success_upper'] is None and r['absolute_accept_probability_gap_upper'] is None
        else:
            assert Fraction(r['fair_bit_guess_success_upper'])==(1+Fraction(r['absolute_accept_probability_gap_upper']))/2
        cases[title]=[r['weight_per_arm'],r['absolute_gap_tickets_upper'],r['fair_bit_guess_success_upper']]
    saturated=deepcopy(doc)
    saturated['arms']['left']['rounds'][1]['private']=999
    rt=calc.evaluate(saturated)
    assert expanded(rt,saturated)==rt['weight_per_arm']==rt['absolute_gap_tickets_upper']
    cases['outer_minimum']=[rt['weight_per_arm'],rt['absolute_gap_tickets_upper']]
    survivor=deepcopy(doc);survivor['prefix']['matched_open']=1
    rt=calc.evaluate(survivor)
    assert rt['middle_on_matched_tickets']==4 and rt['absolute_gap_tickets_upper']==expanded(rt,survivor)==13
    cases['matched_minimum']=[rt['middle_on_matched_tickets'],rt['absolute_gap_tickets_upper']]
    for arm in calc.ARMS:
        asymmetric=deepcopy(doc)
        for side in calc.ARMS:
            if side!=arm:
                asymmetric['arms'][side]={'setup':{'scale':9,'residual':0,'public_first':0},'rounds':[{'public':0,'private':0}]*2}
        rt=calc.evaluate(asymmetric)
        assert rt['absolute_gap_tickets_upper']==expanded(rt,asymmetric)
        cases[arm+'_alone']=rt['absolute_gap_tickets_upper']

    summaries={side:{'total':10,'setup_limit':2,'suffix_bits':2,'strict':False,**doc['arms'][side]['setup']} for side in calc.ARMS}
    paired=deepcopy(doc)
    for arm in paired['arms'].values():arm['setup']=None
    report=calc.evaluate_with_setup(paired,summaries['left'],summaries['right'])
    assert all(report[k]==ref[k] for k in ref)
    strict=deepcopy(summaries['right']);strict.update(strict=True,residual=2)
    stronger=calc.evaluate_with_setup(paired,summaries['left'],strict)
    assert stronger['absolute_gap_tickets_upper']==24
    cases['stronger_terminal_comparison']=stronger['absolute_gap_tickets_upper']
    assert calc.evaluate_with_setup(zero_open(2,1),None,None)['absolute_accept_probability_gap_upper']=='1/2'

    changes=(
        ('first_difference_partition',('prefix','matched_open'),11,'exceed'),
        ('round_count',('arms','right','rounds'),[],'each suffix round'),
        ('negative_mass',('arms','right','rounds',1,'public'),-1,'nonnegative integer'),
        ('refinement',('arms','left','setup','scale'),0,'positive refinement'),
        ('double_counted_refined_mass',('arms','right','setup','residual'),41,'disjoint loss'),
        ('float',('arms','right','setup','scale'),1.5,'nonnegative integer'),
        ('boolean',('prefix','bad'),True,'nonnegative integer'),
        ('different_packet_horizon',('horizon','epochs'),80,'sequential risk horizon'),
        ('changed_game_cap',('packet','domain','outer_resource_caps','n_C'),3,'different full program'),
        ('missing_primitive',('packet','primitive_upper','P_enc'),None,'nonnegative integer or fraction'),
        ('signed_runtime_document',('packet','domain','kind'),'runtime','sequential risk horizon'),
        ('missing_packet_while_open',('packet',),None,'required for matched-open'),
    )
    controls=[]
    for name,path,replacement,error in changes:
        d=deepcopy(doc);parent=d
        for key in path[:-1]:parent=parent[key]
        parent[path[-1]]=replacement
        throws(lambda:calc.evaluate(d),error);controls.append(name)
    for field,value in (('total',9),('suffix_bits',3),('setup_limit',1),('strict',1)):
        s=deepcopy(summaries['left']);s[field]=value
        throws(lambda:calc.evaluate_with_setup(paired,s,summaries['right']),'differs')
        controls.append('detached_certificate_'+field)
    throws(lambda:calc.evaluate_with_setup(doc,summaries['left'],summaries['right']),'empty raw setup slots')
    throws(lambda:calc.evaluate(zero_open(2,1,10**19,2)),'tape length')
    throws(lambda:calc.evaluate(doc,max_fair_bits=1),'materializing')
    with tempfile.TemporaryDirectory() as temporary:
        path=Path(temporary)/'input.json';path.write_text(json.dumps(doc))
        result=subprocess.run([sys.executable,calc.__file__,'evaluate',str(path)],check=True,capture_output=True,text=True)
        assert json.loads(result.stdout)==ref
        left=path.with_name('left.json');left.write_text(json.dumps(summaries['left']))
        right=path.with_name('right.json');right.write_text(json.dumps(summaries['right']))
        path.write_text(json.dumps(paired))
        result=subprocess.run([sys.executable,calc.__file__,'paired',str(path),str(left),str(right)],check=True,capture_output=True,text=True)
        assert json.loads(result.stdout)==report
        large=zero_open(1,0,1,16000)
        path.write_text(json.dumps(large))
        result=subprocess.run([sys.executable,calc.__file__,'evaluate',str(path),'--max-fair-bits','16000'],check=True,capture_output=True,text=True)
        assert '"fair_suffix_tapes": '+calc.normalized(1<<16000,1) in result.stdout
        path.write_text('{"schema":"a","schema":"b"}')
        throws(lambda:calc.load(path),'duplicate JSON field')
    controls+=['overwrite_raw_setup','executable_tape_overflow','exact_output_work_limit','duplicate_json_field']
    files=(Path(__file__).resolve(),Path(calc.__file__).resolve())
    return {'theorem_sha256':calc.PINS[calc.POPULATION],'calculator_sha256':calc.PINS[calc.PACKET],
            'inputs_sha256':{str(p.relative_to(calc.ROOT)):calc.packet.sha(p) for p in files},
            'synthetic_example':{'weight_per_arm':40,'absolute_gap_tickets_upper':22,'guess_success_upper':'31/40'},
            'exact_boundary_cases':cases,'semantic_input_controls':controls}


def main():
    choices=argparse.ArgumentParser(description=__doc__)
    choices.add_argument('mode',choices=('check','example'),default='check',nargs='?')
    print(json.dumps(toy() if choices.parse_args().mode=='example' else check(),sort_keys=True,indent=2))
if __name__=='__main__':
    main()
