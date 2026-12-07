"""Independent enumeration and public examples for the optimality certificate."""
from copy import deepcopy
from functools import lru_cache
from itertools import product
from pathlib import Path
import random
import runpy

HERE = Path(__file__).resolve().parent
OPT = runpy.run_path(str(HERE/'evaluate.py'))
APP = runpy.run_path(str(HERE.parent/'application-authentication-bound/examples.py'))


def call(tag):
    packet = APP['packet']
    data = [('client_send',packet('SendI','request '+tag,'input')),
            ('service_open',packet('ReceiveR','request '+tag,'input')),
            ('service_send',packet('SendR','response '+tag,'output')),
            ('client_open',packet('ReceiveI','response '+tag,'output'))]
    return [{'source':side,'event':event} for side,event in data]


def trial(weight, calls, selected=True, censored=False):
    return {'weight':weight,'selected':selected,'censored':censored,'calls':calls}


def atom(weight, call):
    return {'weight':weight,'events':[item['event'] for item in call]}


def brute_force(law):
    """Enumerate every useful allocation using per-row integer compositions."""
    ns,gs,a,b = OPT['populations'](law)
    eligible = [[row['selected'] and not row['censored'] and not row['other']
                 and all(h==column['events'] for h in row['histories']) for column in gs] for row in ns]

    @lru_cache(None)
    def solve(i, room):
        if i == len(ns):
            return 0
        supply = ns[i]['weight'] * b
        choices = [range(min(c,supply)+1) if allowed else (0,) for c,allowed in zip(room,eligible[i])]
        return max(sum(put)+solve(i+1,tuple(c-x for c,x in zip(room,put)))
                   for put in product(*choices) if sum(put)<=supply)

    return solve(0,tuple(g['weight']*a for g in gs))


def exercise():
    aa,bb = call('A'),call('B')
    zero_response = APP['assumptions']('initiator_receives',0,2)
    zero_request = APP['assumptions']('responder_receives',0,2)
    law = {'schema':1,'game_sha256':zero_response['domain']['game_sha256'],'budget':zero_response['domain']['budget'],
           'native':[trial(1,[]),trial(1,[aa])], 'game':[atom(1,aa),atom(1,bb)],
           'association':[{'native':0,'game':0,'mass':2}]}
    result = OPT['evaluate'](law,zero_response,zero_request)
    assert result['credit_grid_mass']==4 and result['minimum_residual_grid_mass']==0
    assert result['supplied_residual_grid_mass']==2 and result['supplied_ticket_upper']==1
    assert result['bound']['native_failure_tickets_upper']==0
    cert = result['certificate']
    diagnosed = {}

    def reject(name, certificate, message):
        try:
            OPT['certify'](law,zero_response,zero_request,certificate)
        except ValueError as e:
            assert message in str(e),(name,e)
            diagnosed[name]=str(e)
        else:
            raise ValueError('accepted invalid certificate '+name)

    reject('uncertified feasible association', {**cert,'association':law['association']}, 'does not attain')
    reject('duplicate weighted cut charge', {**cert,'game_cut':[0,1,1]}, 'duplicate cut')
    # Equal price alone is insufficient: this mask leaves flexible-to-B uncovered.
    reject('equal-priced mask misses an edge', {**cert,'native_cut':[1],'game_cut':[0]}, 'eligible edge')
    bad=deepcopy(cert);bad['association'][0]['mass']+=1
    reject('excess allocation',bad,'capacity exceeded')

    alternate=[aa[0],aa[3],{'source':'other','event':aa[2]['event']}]
    blocked = {**law,'native':[trial(2,[alternate]),trial(1,[aa],censored=True),
                               trial(1,[aa,bb]),trial(1,[aa],False)],'game':[atom(2,alternate),atom(1,aa)]}
    certificate = OPT['construct'](blocked)
    assert certificate['association']==[] and brute_force(blocked)==0
    blocked_result=OPT['certify'](blocked,zero_response,zero_request,certificate)
    assert blocked_result['minimum_residual_grid_mass']==12
    no_selected={**law,'native':[trial(1,[],False)],'association':[]}
    empty=OPT['evaluate'](no_selected,zero_response,zero_request)
    assert empty['credit_grid_mass']==0 and empty['bound']['selected_probability_upper'] is None
    # Duplicate authentic game atoms, repeated copies of the same native history
    # and a selected no-call row all retain their original indices and weights.
    duplicate = {**law,'native':[trial(3,[aa,aa]),trial(2,[aa]),trial(1,[]),trial(4,[],False)],
                 'game':[atom(1,aa),atom(1,aa),atom(4,bb)]}
    got=OPT['construct'](duplicate)
    assert sum(edge['mass'] for edge in got['association'])==26
    assert got['native_cut']==[2] and got['game_cut']==[0,1]
    large={**law,'native':[trial(10**34,[aa])],'game':[atom(10**47,aa)]}
    assert OPT['construct'](large)['association']==[{'native':0,'game':0,'mass':10**81}]
    rng=random.Random(389)
    kinds=[trial(1,[]),trial(1,[aa]),trial(1,[bb]),trial(1,[aa,aa]),trial(1,[aa,bb]),
           trial(1,[aa],censored=True),trial(1,[alternate]),trial(1,[],False)]
    cases=0
    for _ in range(256):
        ns=[{**rng.choice(kinds),'weight':rng.randrange(3)} for _ in range(rng.randint(1,3))]
        gs=[atom(rng.randrange(3),rng.choice([aa,bb,alternate,[]])) for _ in range(rng.randint(1,3))]
        if not any(r['weight'] for r in ns): ns[0]['weight']=1
        if not any(r['weight'] for r in gs): gs[0]['weight']=1
        tiny={**law,'native':ns,'game':gs}
        actual=OPT['construct'](tiny)
        amount=sum(edge['mass'] for edge in actual['association'])
        assert amount==brute_force(tiny)
        _,_,a,b=OPT['populations'](tiny)
        cap=sum(ns[i]['weight']*b for i in actual['native_cut'])+sum(gs[j]['weight']*a for j in actual['game_cut'])
        assert amount==cap
        cases+=1
    return {'exhaustive_flow_checks_for_seeded_small_laws':cases,'weighted_duplicate_credit':26,
            'excluded_row_credit':0,'excluded_residual':12,'empty_selection_probability':None,'large_integer_credit':10**81,'two_by_two_fixture':{
                'given_upper':1,'optimal_upper':0,'given_residual':2,'optimal_residual':0,'credit':4},
            'invalid_certificates':diagnosed}
