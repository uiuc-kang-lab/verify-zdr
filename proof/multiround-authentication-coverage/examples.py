"""Actual typed-record fixtures for the continuation, equality and one-round laws."""
from copy import deepcopy
from fractions import Fraction
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
MULTI=runpy.run_path(str(HERE/'evaluate.py'))
PRIOR=runpy.run_path(str(HERE.parent/'online-authentication-coverage/examples.py'))
LIVE=runpy.run_path(str(HERE/'runtime.py'))['Reservations']


def fixture():
    names=['00','01','10','11'];calls=[PRIOR['call'](t) for t in names]
    n=[2,4,1,5];g=[5,4,1,2]
    parent,r,q=PRIOR['law']([PRIOR['trial'](w,[c]) for w,c in zip(n,calls)],
                            [PRIOR['atom'](w,c) for w,c in zip(g,calls)])
    first={'native':{'field':'request','labels':{'request '+t:t[0] for t in names}},
           'game':{'field':'request','labels':{'request '+t:t[1] for t in names}}}
    second={'native':{'field':'response'},'game':{'field':'response'}}
    return {'marginals':parent['marginals'],'rounds':[first,second]},r,q


def exercise():
    law,r,q=fixture()
    opt=MULTI['run'](law,r,q)
    assert MULTI['run'](law,r,q,opt['certificate'])==opt
    horizon=opt['result']
    assert (horizon['credit_grid'],horizon['retrospective_credit_grid'],horizon['native_ticket_upper'])==('60',108,7)
    short=MULTI['run']({**law,'rounds':law['rounds'][:1]},r,q)
    greedy=deepcopy(opt['rule'])
    root=next(node for node in greedy if not node['native_prefix'])
    root['rule']=short['rule'][0]['rule']
    achieved=MULTI['run'](law,r,q,fixed_rule=greedy)
    assert (achieved['result']['credit_grid'],achieved['result']['native_ticket_upper'])==('48',8)
    assert not achieved['result']['optimality_certified']
    # Enumerate all 73 possible root tables on their original 72/72 grid.
    # In each child the second public response uniquely identifies its history.
    # Even perfect response scheduling can match only the smaller conditional
    # mass of the one common type in the rectangle.
    immediate=[[Fraction(5,18),Fraction(4,9)],[Fraction(1,36),Fraction(5,18)]]
    continuation=[[Fraction(1,3),Fraction(2,3)],[Fraction(1,6),Fraction(1,3)]]
    def total(k,p):
        return k*(p[0][0]+p[1][1])+(72-k)*(p[0][1]+p[1][0])
    now=[total(k,immediate) for k in range(73)];later=[total(k,continuation) for k in range(73)]
    assert now.index(max(now))==72 and now.count(max(now))==1 and max(now)==40
    assert later.index(max(later))==0 and later.count(max(later))==1 and max(later)==60
    assert later[72]==48 and short['result']['credit_grid']=='40'

    one=PRIOR['ONLINE'];matches=[]
    for left in ('empty','request'):
        for right in ('empty','request'):
            previous={'marginals':law['marginals'],'cut':{'native':left,'game':right}}
            old=one['certify'](previous,r,q,one['construct'](previous))
            current=MULTI['run']({**law,'rounds':[{'native':{'field':left},'game':{'field':right}}]},r,q)['result']
            assert old['online_credit_grid']==current['credit_grid']
            assert old['scaled_two_law_bound']==current['scaled_two_law_bound']
            matches.append([left,right])
    empty=MULTI['run']({**law,'rounds':[]},r,q)
    previous={'marginals':law['marginals'],'cut':{'native':'empty','game':'empty'}}
    assert empty['result']['credit_grid']==one['certify'](previous,r,q,one['construct'](previous))['online_credit_grid']
    # One additional uninformative reservation after feedback keeps both costs and masses.
    long=MULTI['run']({**law,'rounds':law['rounds']+[{'native':{'field':'empty'},'game':{'field':'empty'}}]},r,q)
    assert long['result']['credit_grid']=='60' and long['result']['scaled_two_law_bound']==horizon['scaled_two_law_bound']
    assert all(x['experiment_weight']==12 for x in horizon['scaled_two_law_bound']['query_bounds'].values())

    # The same actual game observations can follow two different earlier
    # native reservations. The policy can use its own earlier public choice.
    mixed=deepcopy(opt['rule'])
    mr=next(node for node in mixed if not node['native_prefix'])
    mr['rule']=MULTI['POLICY']['make_rule']([[36,36],[36,36]],['0','1'],['0','1'])
    mixed_run=MULTI['run'](law,r,q,fixed_rule=mixed)
    assert mixed_run['result']['credit_grid']=='54'
    lo=LIVE(mixed_run['dispatcher']);hi=LIVE(mixed_run['dispatcher'])
    assert (lo.reserve('request 01',lambda n:0),hi.reserve('request 01',lambda n:n-1))==('0','1')
    assert lo.reserve('response 01',lambda n:0)=='response 01'
    assert hi.reserve('response 01',lambda n:0) in ('response 10','response 11')
    errors={}
    def reject(name,func,msg):
        try:func()
        except ValueError as e:
            assert msg in str(e),(name,e);errors[name]=str(e)
        else:raise ValueError('accepted invalid public tree '+name)
    bad=deepcopy(opt['certificate']);bad.append(deepcopy(bad[0]))
    reject('allow two policies at the same public history',lambda:MULTI['run'](law,r,q,bad),'duplicate public-history')
    # The root selects an off-diagonal cell; even a zero-probability child
    # must be priced for comparison against a competing policy.
    unreachable=[x for x in opt['certificate'] if not(x['native_prefix']==['0'] and x['game_prefix']==['0'])]
    reject('omit an alternative reachable continuation',lambda:MULTI['run'](law,r,q,unreachable),'missing public-history')
    priced=deepcopy(opt['certificate'])
    rt=next(node for node in priced if not node['native_prefix'])
    rt['native_prices']=['0','0'];rt['game_prices']=['0','0']
    reject('ignore positive continuation value',lambda:MULTI['run'](law,r,q,priced),'ignores a future branch')
    greedy_cert=deepcopy(opt['certificate']);next(n for n in greedy_cert if not n['native_prefix'])['rule']=root['rule']
    reject('label an immediately optimal rule horizon optimal',lambda:MULTI['run'](law,r,q,greedy_cert),'continuation bound')
    out_of_order=deepcopy(law);out_of_order['rounds'].reverse()
    reject('condition on future response before the past request',lambda:MULTI['run'](out_of_order,r,q),'unordered public')
    absent=deepcopy(law);del absent['marginals']['game'][0]['events'][2]
    reject('remove missing game replies during a later round',lambda:MULTI['run'](absent,r,q),'missing or unordered')
    leak=deepcopy(opt['certificate']);leak[0]['next_game_reply']='response 00'
    reject('key a decision on unobserved next reply',lambda:MULTI['run'](law,r,q,leak),'invalid public node')
    broken=deepcopy(law);del broken['rounds'][0]['game']['labels']['request 11']
    reject('drop an unlabelled positive-weight public class',lambda:MULTI['run'](broken,r,q),'outside preannounced')
    watcher=LIVE(opt['dispatcher'])
    first=watcher.reserve('request 01',lambda n:0)
    assert first=='0'
    second=watcher.reserve('response 01',lambda n:0)
    assert second=='response 01' and watcher.native==(first,second)
    another=LIVE(opt['dispatcher']);assert another.reserve('request 01',lambda n:n-1)=='0'
    assert another.reserve('response 11',lambda n:n-1)=='response 00'
    forged=LIVE(opt['dispatcher'])
    reject('substitute a class label for the first raw ciphertext',lambda:forged.reserve('1'),'unknown public wire')
    reject('make a further reservation after termination',lambda:watcher.reserve('response 01'),'no further reservation')

    with tempfile.TemporaryDirectory() as tmp:
        base=Path(tmp);paths=[]
        for label,data in [('law',law),('response',r),('request',q)]:
            p=base/(label+'.json');p.write_text(json.dumps(data));paths.append(p)
        cmd=[sys.executable,'-B',HERE/'evaluate.py',*paths]
        out=json.loads(subprocess.check_output(cmd,cwd=base));cf=base/'certificate.json';cf.write_text(json.dumps(out['certificate']))
        assert out==json.loads(subprocess.check_output([*cmd,'--certificate',cf],cwd=base))
        rules=base/'public.json';rules.write_text(json.dumps(out['dispatcher']))
        feedback=json.dumps('request 01')+'\n'+json.dumps('response 01')+'\n'
        actual=subprocess.check_output([sys.executable,'-B',HERE/'runtime.py',rules],input=feedback,text=True,cwd=base)
        chosen=list(map(json.loads,actual.splitlines()))
        assert chosen[0]=='0' and chosen[1] in ('response 00','response 01')
    return {'same_game_history_two_native_reservations':True,'mixed_policy_grid':54,'conditional_second_action':['response 01','response 00'],'public_stdin_rounds':2,'root_policies_enumerated':73,'two_round_grid':144,'first_round_max':40,
            'greedy_with_best_suffix':48,'horizon_optimum':60,'retrospective_optimum':108,
            'native_ticket_upper':7,'greedy_native_ticket_upper':8,'full_game_weight':12,
            'one_cut_replays':matches,'empty_horizon':True,'extra_no_information_round':True,'rejected_controls':errors}


if __name__=='__main__':
    print(json.dumps(exercise(),sort_keys=True,indent=2))
