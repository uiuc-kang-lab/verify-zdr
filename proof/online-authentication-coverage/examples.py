"""Public finite-law examples and an independent integer-plan enumerator."""
from copy import deepcopy
from fractions import Fraction
from itertools import product
from pathlib import Path
import json
import subprocess
import sys
import tempfile
import random
import runpy

HERE=Path(__file__).resolve().parent
ONLINE=runpy.run_path(str(HERE/'evaluate.py'))
OFF=runpy.run_path(str(HERE.parent/'optimal-authentication-coverage/examples.py'))
call,atom,trial=OFF['call'],OFF['atom'],OFF['trial']


def law(native,game,cut='request'):
    b=sum(g['weight'] for g in game)
    response=OFF['APP']['assumptions']('initiator_receives',0,b)
    request=OFF['APP']['assumptions']('responder_receives',0,b)
    marginals={'native':native,'game':game,'schema':1,'game_sha256':response['domain']['game_sha256'],
               'budget':response['domain']['budget']}
    return {'cut':{'native':cut,'game':cut},'marginals':marginals},response,request


def enumerate_plans(supply,demand,gain):
    def solve(i,remaining):
        if i==len(supply): return Fraction(0)
        scores=[]
        for row in product(*(range(min(c,supply[i])+1) for c in remaining)):
            if sum(row)!=supply[i]: continue
            v=sum(p*g for p,g in zip(row,gain[i]))
            scores.append(v+solve(i+1,tuple(c-p for c,p in zip(remaining,row))))
        return max(scores)
    return solve(0,tuple(demand))


def exercise():
    a=call('same');b=deepcopy(a)
    for j in (2,3): b[j]['event']['fields'][11]='later response B'
    c=call('distinct request')
    hidden,r,q=law([trial(1,[a]),trial(1,[b])],[atom(1,a),atom(1,b)])
    paired,r2,q2=law([trial(1,[a]),trial(1,[c])],[atom(1,a),atom(1,c)])
    def run(l,r,q):
        cert=ONLINE['construct'](l)
        return cert,ONLINE['certify'](l,r,q,cert)
    cert,h=run(hidden,r,q);good,ok=run(paired,r2,q2)
    assert (h['online_credit_grid'],h['retrospective_credit_grid'],h['native_ticket_upper'])==('2',4,1)
    assert h['selected_probability_upper']=='1/2' and ok['online_credit_grid']=='4' and ok['native_ticket_upper']==0
    decide=ONLINE['POLICY']['decide']
    for bucket in good['rule']:
        for ticket in range(bucket['tickets']):
            assert decide(good['rule'],bucket['game_view'],ticket)==bucket['game_view']
    # Vary a non-public directional key and the later response together without
    # altering either marginal's public request class.
    modified=deepcopy(hidden)
    for row in modified['marginals']['native']:
        for item in row['calls'][0]:
            item['event']['fields'][8]='private-key-X'
    assert ONLINE['construct'](modified)['rule']==cert['rule']
    fractional,fr,fq=law([trial(1,[a]),trial(1,[b]),trial(1,[c])],[atom(1,a),atom(2,b),atom(1,c)])
    _,f=run(fractional,fr,fq)
    assert (f['online_credit_grid'],f['denominator_scale'],f['game_weight'],f['native_ticket_upper'])==('7',3,4,1)
    assert all(v['experiment_weight']==4 for v in f['scaled_two_law_bound']['query_bounds'].values())
    noninteger,ir,iq=law([trial(1,[a]),trial(2,[b]),trial(1,[c])],[atom(1,a),atom(2,b),atom(1,c)])
    _,weighted=run(noninteger,ir,iq)
    assert (weighted['online_credit_grid'],weighted['denominator_scale'],
            weighted['scaled_two_law_bound']['native_failure_tickets_upper'],
            weighted['native_ticket_upper'])==('32/3',3,4,1)

    # The unobserved native and game mass remains in the original conditional
    # populations even though it cannot provide successful attribution credit.
    none,rr,rq=law([trial(1,[],False),trial(2,[],censored=True)],[atom(1,a)],'empty')
    _,zero=run(none,rr,rq);assert zero['online_credit_grid']=='0' and zero['selected_probability_upper']=='1'
    empty,rr,rq=law([trial(1,[],False)],[atom(1,a)],'empty')
    assert run(empty,rr,rq)[1]['selected_probability_upper'] is None
    errors={}
    def reject(name,func,message):
        try:func()
        except ValueError as e:
            assert message in str(e),(name,e);errors[name]=str(e)
        else:raise ValueError('accepted invalid policy '+name)
    hidden_cut=deepcopy(hidden);hidden_cut['cut']['game']='next_reply'
    reject('use an unreleased reply as an observation',lambda:ONLINE['construct'](hidden_cut),'unsupported public cut')
    no_call=deepcopy(hidden);no_call['marginals']['native'].append(trial(1,[]))
    reject('condition away a native trial without a request',lambda:ONLINE['construct'](no_call),'lacks a common')
    no_send=deepcopy(hidden);no_send['marginals']['game'].append({'weight':1,'events':[]})
    reject('condition away a game atom without a request',lambda:ONLINE['construct'](no_send),'does not reach')
    future=deepcopy(cert);future['rule'][0]['choices'][0]['answer']='terminal value'
    reject('make hidden completion an argument to the public dispatcher',
           lambda:ONLINE['certify'](hidden,r,q,future),'private or unsupported')
    baddual=deepcopy(cert);baddual['native_prices']=['0'];baddual['game_prices']=['0']
    reject('underprice the hidden completion rectangle',lambda:ONLINE['certify'](hidden,r,q,baddual),'dual price below')
    nonopt=deepcopy(good)
    nonopt['rule'][0]['choices'],nonopt['rule'][1]['choices']=nonopt['rule'][1]['choices'],nonopt['rule'][0]['choices']
    reject('accept a feasible but suboptimal policy',lambda:ONLINE['certify'](paired,r2,q2,nonopt),'does not attain')
    reject('allow a lottery ticket outside its public interval',lambda:decide(cert['rule'],'request same',4),'outside public')
    rng=random.Random(393);trials=0
    for _ in range(128):
        n=rng.randint(1,3);m=rng.randint(1,3);total=rng.randint(max(n,m),8)
        def distribution(k):
            cuts=sorted(rng.sample(range(1,total),k-1))
            return [b-a for a,b in zip([0]+cuts,cuts+[total])]
        supply,demand=distribution(n),distribution(m)
        gain=[[Fraction(rng.randint(0,6),7) for _ in demand] for _ in supply]
        x,l,v=ONLINE['POLICY']['transportation'](supply,demand,gain)
        primal=sum(x[i][j]*gain[i][j] for i in range(n) for j in range(m))
        assert primal==enumerate_plans(supply,demand,gain)
        assert primal==sum(p*t for p,t in zip(supply,l))+sum(p*t for p,t in zip(demand,v))
        assert all(l[i]+v[j]>=gain[i][j] for i in range(n) for j in range(m))
        trials+=1
    with tempfile.TemporaryDirectory() as folder:
        w=Path(folder)
        inputs=[]
        for name,doc in [('law',paired),('response',r2),('request',q2)]:
            path=w/(name+'.json');path.write_text(json.dumps(doc));inputs.append(path)
        cli=[sys.executable,'-B',HERE/'evaluate.py']
        solved=json.loads(subprocess.check_output([*cli,'solve',*inputs],cwd=w))
        cf=w/'certificate.json';cf.write_text(json.dumps(solved['certificate']))
        validated=json.loads(subprocess.check_output([*cli,'verify',*inputs,cf],cwd=w))
        assert solved==validated
        rule=w/'public-rule.json';rule.write_text(json.dumps(solved['certificate']['rule']))
        dispatcher=[sys.executable,'-B',HERE/'policy.py',rule,json.dumps('request distinct request')]
        assert json.loads(subprocess.check_output(dispatcher,cwd=w))=='request distinct request'
        assert json.loads(subprocess.check_output([*dispatcher,'--ticket','1'],cwd=w))=='request distinct request'
    return {'standalone':{'solve_verify':True,'public_os_draw':True,'replayed_ticket':True},
            'separation':{'grid':4,'online_credit':2,'retrospective_credit':4,'online_ticket_upper':1},
            'publicly_distinguishable':{'online_credit':4,'retrospective_credit':4,'online_ticket_upper':0},
            'fractional_transport':{'native_scale':3,'original_game_weight':4,'original_native_upper':1,
                                    'fractional_score':'32/3','scaled_native_upper':4},
            'exhaustive_policy_instances':trials,'rejected_controls':errors}

if __name__=='__main__':
    import json
    print(json.dumps(exercise(),indent=2,sort_keys=True))
