"""Non-deployment budgets and two-owner runs from the selected original fixtures."""
from copy import deepcopy
from fractions import Fraction
from pathlib import Path
import json,sys
import calculator as estimate
from stage import LAW,EXEC,RISK,load


def program():
    # The two selected public fixed-base vectors can be independently generated
    # from published chosen indices and are present in the 45-vector native check.
    from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey
    def key(i):
        return X25519PrivateKey.from_private_bytes((8*((1<<251)+i)).to_bytes(32,'little')).public_key().public_bytes_raw().hex()
    a=key(1);q=key(27742317777372353535851937790883648494)
    plan=[dict(at=0,kind='source',slot='client-primary/0',zero='direct',one='refused'),
          dict(at=1,kind='generation',slot='service-A/draw0',zero=a,one=q),
          dict(at=2,kind='generation',slot='service-B/draw0',zero=a,one=q)]
    return plan


def fixed_source(core):
    return core.hashed('independently supplied example joint source laws and capture association')


def source_projection():
    return {'direct':2,'recovered':2,'pending':0,'refused':1}


def bind(core,work,excluded):
    domain=estimate.manifest(core,work['observer'],program(),source_projection(),excluded,fixed_source(core))
    work['association']['common_coarse_observer']=domain
    work['workload']['association']['one_common_feasible_driver_and_observer']=domain


def reprice(core,root,work):
    w,_=core.libraries(root);loader=load('selected_ordinary_prices',root/'proof/release-workload-estimate/fixtures.py')
    return loader.prices(w.prepare(root,work['workload']))


def original(root,profile):
    core,_,pins=estimate.parents(root)
    saved=sys.modules.get('refine');old=sys.modules.get('stage')
    sys.modules['refine']=core
    sys.modules['stage']=load('fixture_staging',(root/LAW).with_name('stage.py'))
    try:workload_cases=load('older_examples',(root/LAW).with_name('cases.py'))
    finally:
        for k,v in [('refine',saved),('stage',old)]:
            if v is None:del sys.modules[k]
            else:sys.modules[k]=v
    caps=json.loads((root/LAW).with_name('captures.json').read_bytes())
    work,prices=workload_cases.experiment(root,caps,profile)
    # Use the exact four-action portable #577 policy instead of counting the
    # older fixture's extra quiet invocations. Its completed and failed cases
    # have the same environment, host and test.
    pick=lambda xs:[deepcopy(xs[i]) for i in (0,1,5,6)] if xs else []
    for arm in work['ordinary'].values():
        for row in arm:row['steps']=pick(row['steps']);row['origin_sha256']=core.hashed(row['steps'])
    for b in work['banks']:
        b['steps']=pick(b['steps']);b['origin_sha256']=core.hashed(b['steps'])
    prog=[]
    for i in (0,1,5,6):
        a=deepcopy(caps['full'][i]['action']);b=deepcopy(a)
        if a['op']=='finish':b['stop']=True
        prog.append({'zero':a,'one':b})
    work['observer'].update(program=prog,signal_on_record={'address':[1,6],'status':0})
    work['selection']['observer_sha256']=core.hashed(work['observer'])
    captured=pins[EXEC]['ordinary']['captured_words']
    for b in work['banks']:
        actual=core.bank(b,work['observer'],12)['history']
        if b['id'] in ('open-full','bad-full'):assert actual==captured['completed']['covered_word']
        if b['id']=='open-failed':assert actual[:3]==captured['failed']['retained_prefix']
    bind(core,work,False)
    prices=reprice(core,root,work)
    report=core.evaluate(root,work,prices)
    return work,prices,report


def certificate(root,work,base):
    core,_,pins=estimate.parents(root)
    images=pins[RISK]['images'];profile=base['profile']
    plan=program();a=plan[1]['zero'];q=plan[1]['one']
    captures=pins[EXEC]['ordinary']['captured_words']
    def obj(name,prefix,variant):
        v=captures.get(variant,{'covered_word':[],'retained_prefix':None,'partial_turn':None})
        return {'id':name,'weight':0,'prefix':[prefix],'word':v['covered_word'],'retained':v['retained_prefix'],
                'partial':v['partial_turn'],'origin_sha256':core.hashed([prefix,v])}
    endpoints={v['id']:v for v in (obj('opened','open','completed'),obj('unknown','open','failed'),obj('closed','closed',None),
                                    obj('diverged','bad','completed'))}
    entries=[];by_link={};l={};r={}
    direct={'returned':True,'events':[{'positive':48}]}
    recovered={'returned':True,'events':['error',{'positive':48}]}
    deny={'returned':True,'events':['refused']}
    for cell in base['cells']:
        n=cell['weight'];t=cell['target'];cid=core.hashed(cell)
        def add(m,x,y,source,second):
            nonlocal n
            assert 0<m<=n;n-=m
            sample=[source,a,second] if x!='closed' else [None,None,None]
            entries.append({'ticket':'ticket-'+str(len(entries)),'weight':m,'cell':cid,'reached':x,'end':y,'native':sample})
            by_link[t,x]=by_link.get((t,x),0)+m;l[x]=l.get(x,0)+m;r[y]=r.get(y,0)+m
        if t=='open-failed':
            # All five already pay #575. A failed transfer and an original
            # collection refusal are both visible in the raw diagnostic here.
            add(n,'unknown','unknown',deny,a)
        elif t=='open-full' and cell['class']=='matched' and cell['packet']=='kept':
            add(2,'unknown','opened',deny,a)
            add(2,'opened','unknown',deny,a)
            add(1,'opened','opened',direct,q)
            add(1,'opened','unknown',direct,a)
            add(n,'opened','opened',recovered,a)
        else:
            name={'closed':'closed','open-full':'opened','bad-full':'diverged'}[t]
            add(n,name,name,recovered,a)
    def population(weights):return [dict(endpoints[name],weight=w) for name,w in weights.items()]
    cert={'schema':'stopped-entropy-application/v1','workload_sha256':core.hashed(work),'program':plan,
          'source_evidence':fixed_source(core),
          'reached':population(l),'final':population(r),
          'links':[{'bank':k,'reached':x,'weight':n} for (k,x),n in by_link.items()],'rows':entries}
    xs=estimate.collect(core,cert['reached'],work['observer'],12);ys=estimate.collect(core,cert['final'],work['observer'],12)
    for z in cert['final']:z['simulator_returns']=estimate.simulation(plan,ys[z['id']])
    cert['entropy']={'schema':'paired-entropy-prefix-v1','profile':profile,'images':{'client':images['client'],'service':images[profile]},
      'fixed_subjects':estimate.subjects(core,work,cert),'source_projection':source_projection(),
      'exclude_repeats':False,'prior_arities':{},'declared_weight':base['common_weight'],
      'rows':[{'ticket':z['ticket'],'weight':z['weight'],'active':True,
               'events':estimate.traces(core,plan,xs[z['reached']],ys[z['end']],z['native'])} for z in entries]}
    return cert


def exercise(root):
    core,risk,_=estimate.parents(root);out={};bad=[]
    for profile in ('original','framed'):
        work,prices,b=original(root,profile);cert=certificate(root,work,b)
        z=estimate.evaluate(root,work,cert,prices)
        assert z['disjoint_fees']=={'model':5,'execution':2,'refusal':2,'different_key':1,'unexplained_or_unknown':1}
        assert z['raw_parent_fees']=={'model':5,'execution':7,'entropy':10,'final_observed_or_unknown':10}
        assert z['final_accepts_interval']==[31,39] and z['device_accepts']==39
        assert z['application']=={'ordinary_cost_common_tickets':21,'gap_common_tickets':32,'fair_guess_upper':'5/6'}
        empty=estimate.evaluate(root,work,cert)
        assert empty['new_union_tickets']==11 and empty['application'] is None
        work2=deepcopy(work);bind(core,work2,True);fees2=reprice(core,root,work2)
        repeat=deepcopy(cert);repeat['entropy']['exclude_repeats']=True;repeat['workload_sha256']=core.hashed(work2)
        repeat['entropy']['fixed_subjects']=estimate.subjects(core,work2,repeat)
        z2=estimate.evaluate(root,work2,repeat,fees2);z2risk=z2['raw_entropy']
        assert z2risk['equal_key_first_hits']>0 and z2risk['positive_excess_numerator']>0
        assert sum(z2['disjoint_fees'].values())==z2['new_union_tickets']<=z2['common_weight']
        out[profile]={'pricing':z,'unpriced_application':empty['application'],
            'excluded_duplicate_policy':{'raw_repeat':z2risk['equal_key_first_hits'],'first':z2risk['first'],
             'paid_after_prior_losses':z2['disjoint_fees'].get('repeated_key',0),'disjoint_fees':z2['disjoint_fees'],
             'all_stage_units':z2['new_union_tickets'],'positive_excess_numerator':z2risk['positive_excess_numerator'],
             'risk_denominator':z2risk['risk_denominator']}}
        if profile=='framed':continue
        def reject(name,change,error,bind=False):
            q=deepcopy(cert);change(q)
            if bind:q['entropy']['fixed_subjects']=estimate.subjects(core,work,q)
            try:estimate._evaluate(root,work,q,b)
            except (ValueError,TypeError) as e:
                if error not in str(e):raise
                bad.append(name)
            else:raise AssertionError(name+' accepted')
        def weighted(q):
            q['links'][0]['weight']+=1;q['links'][1]['weight']-=1
        reject('same total wrong model link marginal',weighted,'#577 link marginal',True)
        reject('future simulated source on stopped endpoint',lambda q:next(row for row in q['final'] if row['id']=='closed')['simulator_returns'].__setitem__(0,'direct'),
               'through its own cut',True)
        reject('different simulator on equally weighted hidden cases',lambda q:q['entropy']['fixed_subjects'].update(simulator='0'*64),'different simulator')
        reject('caller supplied selective activation',lambda q:q['entropy']['rows'][0].update(active=False),'selective entropy')
        reject('new entropy row without original transport ticket',lambda q:q['entropy']['rows'][0].update(ticket='forged-ticket'),'different finite ticket')
        reject('changed simulator source without changing workload',lambda q:q['program'][0].update(zero='recovered'),'through its own cut')
        reject('wrong selected release',lambda q:q['entropy'].update(profile='framed'),'different simulator')
        reject('waive key charges after seeing the outcome',lambda q:q['entropy'].update(exclude_repeats=True),'original priced driver')
        reject('announce a new source projection after stopping',lambda q:q['entropy']['source_projection'].update(refused=2),'original priced driver')
        reject('renormalize only after completion',lambda q:q['entropy'].update(declared_weight=39),'wrong common mass')
        reject('wrong horizon',lambda q:q['program'][-1].update(at=12),'outside ordered horizon')
        reject('registration treated as another fresh generation',lambda q:q['program'][-1].update(slot=q['program'][-2]['slot']),'reused simulator slot')
        reject('erase the actual collector retry/error path',lambda q:q['rows'][0]['native'][0].update(events=[{'positive':48}]),'stopped entropy witness',True)
        reject('logical source completed while collection is live',lambda q:q['rows'][0]['native'][0].update(events=[{'positive':47}]),'before source ended',True)
        reject('reinterpret partial bytes as completed word',lambda q:next(x for x in q['reached'] if x['id']=='unknown').update(word=[]),'incoherent partial cut',True)
        reject('attach source operation after closed handoff',lambda q:next(z for z in q['rows'] if z['reached']=='closed')['native'].__setitem__(0,{'returned':False,'events':[]}),'data after stop',True)
        reject('target conditional on changed rows instead of its original measure',lambda q:(q['final'][0].update(weight=q['final'][0]['weight']+1),q['final'][1].update(weight=q['final'][1]['weight']-1)),'final-endpoint marginal',True)
        # Exchange one unit of a matched/cut cell for a matched/kept cell
        # from the SAME issued bank. All four individual marginals remain
        # unchanged, including the unknown-target law.
        def refused(q):
            col={core.hashed(z):z for z in b['cells']}
            cut=next(z for z in q['rows'] if col[z['cell']]['class']=='matched' and col[z['cell']]['packet']=='cut')
            change=next(z for z in q['rows'] if col[z['cell']]['target']=='open-full' and z['end']=='unknown' and z['weight']==1)
            split=deepcopy(cut);split.update(ticket='split-cut',weight=1);cut['weight']-=1
            split['cell'],change['cell']=change['cell'],split['cell'];q['rows'].append(split)
            e=next(r for r in q['entropy']['rows'] if r['ticket']==cut['ticket'])
            e['weight']-=1;q['entropy']['rows'].append(dict(e,ticket='split-cut',weight=1))
        reject('same marginal but change an already refused row',refused,'already refused or unmatched',True)
        assert estimate.simulation([{'at':1,'zero':'z','one':'o'}],{'hist':[{'signal':'01'},{'signal':'00'}]})==['o']
        # Unequal stops: left still has a scheduled fourth native operation
        # after the other run ends. Keep its reached source record locally and
        # omit it from the matched diagnostic; never put a row out of support.
        plan=cert['program']+[dict(at=3,kind='source',slot='extra',zero='direct',one='refused')]
        left={'prefix':['open'],'hist':[{'signal':'00'}]*4};right=dict(left,hist=left['hist'][:3])
        tape=[{'returned':True,'events':[{'positive':48}]},plan[1]['zero'],plan[2]['zero'],{'returned':False,'events':[]}]
        assert len(estimate.traces(core,plan,left,right,tape))==3 and estimate.simulation(plan,right)[3] is None
        assert estimate.simulation(plan,left)[3]=='direct'
    return out,bad
