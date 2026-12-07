"""Benign finite examples of common policy mixtures and failed alternate normalizations."""
from copy import deepcopy
from fractions import Fraction

import check_application_bound as prior
from policy_mixture import SCHEMA, compose_reports, evaluate


def stopped_case(example):
    # An independent policy with a different first action, no live handoffs and one fair suffix ticket.
    case = deepcopy(example)
    case['application']['horizon'].update(suffix_rounds=0)
    case['application'].update(arms=None, packet=None)
    case['acquisitions'] = None
    case['measurement']['policy'][0]['action'] = 'ask for challenge B then stop'
    case['measurement']['kernel'][0]['action'] = 'ask for challenge B then stop'
    for row in case['measurement']['gate']:
        row['handoff'] = False
    del case['measurement']['extract']
    return case


def branch(label, m, case):
    return {'seed':label, 'weight':m, 'case':case}


def vectors():
    live = prior.case()
    stop = stopped_case(live)
    branches = [branch('challenge A',1,live),branch('challenge B',3,stop),branch('unused',0,None)]
    doc = dict(schema=SCHEMA,seeds=branches)
    report = evaluate(doc)
    assert [(r['conditional_tickets'],r['conditional_cost'],r['ticket_factor']) for r in report['positive_seeds']] == [(64,23,1),(16,2,12)]
    assert (report['weight_per_arm'],report['absolute_gap_tickets_upper'],report['fair_bit_guess_success_upper']) == (256,47,'303/512')
    # Enumerate tagged transcripts independently. The stopped policy still exposes its measured
    # history and cannot produce a suffix; its test on that public history can accept.
    law = {
        'challenge A': ([('ok',('answered',))]*23+[('ok',())]*41, [('ok',())]*64),
        'challenge B': ([('early stop',())]*2+[('normal stop',())]*14, [('normal stop',())]*16),
    }
    def observed(seed, t):
        return (seed=='challenge A' and t[1]==('answered',)) or (seed=='challenge B' and t[0]=='early stop')
    tags, erased = [], []
    for arm in (0,1):
        tickets = [(key,t) for row in report['positive_seeds'] for key in [row['seed']]
                   for t in law[key][arm] for _ in range(row['ticket_factor'])]
        tags.append(sum(observed(k,t) for k,t in tickets))
        erased.append(sum(bool(t[1]) for _,t in tickets))
        assert len(tickets)==256
        assert sum(k=='challenge B' for k,t in tickets)==192
    assert tags==[47,0] and erased==[23,0]
    normalized = Fraction(23,64)/4+3*Fraction(2,16)/4
    naive = Fraction(23+3*2,64+3*16)
    assert normalized==Fraction(47,256) and naive!=normalized
    # Both arm conditionals are IDENTICAL; sampling the seeds using arm-dependent
    # weights still distinguishes the complete views whenever the policy is visible.
    hist = {'cold':'early stop','hot':'normal stop'}
    accept = lambda k: hist[k]=='early stop'
    source,reference = ({'cold':3,'hot':1},{'cold':1,'hot':3})
    altered_gap=Fraction(sum(m*accept(k) for k,m in source.items()),4)-Fraction(sum(m*accept(k) for k,m in reference.items()),4)
    assert altered_gap==Fraction(1,2)
    empty = evaluate(dict(schema=SCHEMA,seeds=[branch('absent',0,None)]))
    assert empty['weight_per_arm']==0 and empty['absolute_accept_probability_gap_upper'] is None and empty['fair_bit_guess_success_upper'] is None
    checks = []
    def captured(case):
        checks.append(case)
        return prior.joined.evaluate(case)
    custom = evaluate(dict(schema=SCHEMA,seeds=branches[:2]+[dict(seed='absent',weight=0)]),evaluator=captured)
    assert custom==report and checks==[live,stop]
    reports = [dict(seed=b['seed'],weight=b['weight'],report=prior.joined.evaluate(b['case'])) for b in branches[:2]]
    assert compose_reports(reports+[dict(seed='skipped',weight=0)])==report
    huge = 1<<16000
    synthetic = lambda k,w,c: dict(seed=k,weight=w,report={
        'case_sha256':'a'*64,'bound':{'weight_per_arm':1,'absolute_gap_tickets_upper':c}})
    fixed = compose_reports([synthetic('reject',4,0), synthetic('accept',1,1)])
    assert fixed['common_multiple']==1 and fixed['absolute_accept_probability_gap_upper']=='1/5'
    big = compose_reports([synthetic('reject',huge,0),synthetic('accept',1,1)])
    assert big['absolute_accept_probability_gap_upper'].startswith('1/') and len(big['absolute_accept_probability_gap_upper'])>4300
    z=deepcopy(stop);z['measurement']['starts']=[]
    failures = {}
    bad = {'positive_empty_fiber':[branch('unrealized',1,z)], 'positive_without_case':[branch('absent',1,None)],
           'conditional_on_zero':[branch('absent',0,stop)], 'duplicate_seed':[branches[0],branches[0]],
           'separate_arm_weights':[{'seed':'A','device_weight':3,'reference_weight':1,'case':live}]}
    for name, entries in bad.items():
        try:
            evaluate(dict(schema=SCHEMA,seeds=entries))
        except ValueError as err:
            failures[name]=str(err)
        else:
            raise ValueError('policy mixture accepted '+name)
    return dict(positive_seeds=report['positive_seeds'],weight_per_arm=256,cost=47,tagged_accept=tags,erased_accept=erased,
                fair_bit_guess_success_upper='303/512',naive_pooled_gap=str(naive),proper_gap=str(normalized),
                unequal_arm_weights_with_zero_conditional_gap=str(altered_gap),zero_total_probability=None,
                negative_inputs=failures,custom_evaluator_calls=len(checks),large_ratio_length=len(big['absolute_accept_probability_gap_upper']))
