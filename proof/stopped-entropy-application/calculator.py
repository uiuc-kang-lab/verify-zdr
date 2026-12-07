"""Price stopped entropy and key outcomes on one original, reached application population."""
import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
import json
from pathlib import Path
import sys
from stage import HERE, LAW, EXEC, RISK, load, receipts, sha


def need(ok,message):
    if not ok:raise ValueError(message)


@lru_cache(None)
def parents(root):
    pins=receipts(root)
    old=sys.modules.get('stage')
    sys.modules['stage']=load('workload_stage_for_prices',(root/LAW).with_name('stage.py'))
    try:
        core=load('stopped_workload_price',(root/LAW).with_name('refine.py'))
    finally:
        if old is None:del sys.modules['stage']
        else:sys.modules['stage']=old
    risk=load('stopped_entropy_price',(root/RISK).with_name('price.py'))
    return core,risk,pins


def pool(value,core):
    core.exact(value,('returned','events'),'actual collector cut')
    returned=value['returned'];need(type(returned) is bool,'unknown collector return')
    lane,remaining,got,active=0,3,0,True
    for e in core.array(value['events'],'source returns'):
        need(active,'event after source completion')
        if isinstance(e,dict):
            core.exact(e,['positive'],'positive slice')
            n=core.num(e['positive'],'positive byte count')
            need(0<n<=48-got,'invalid positive source count')
            got+=n;remaining=3;active=got<48
        elif e=='refused':active=False
        elif e in ('error','unavailable','retry'):
            need(e!='unavailable' or lane>0,'device-only unavailable on initial source')
            if e=='retry' and remaining>1:remaining-=1
            elif lane==4:active=False
            else:lane+=1;remaining=3
        else:raise ValueError('unknown collector return')
    need(not returned or not active,'declared return before source ended')
    return 'pending' if not returned else 'refused' if got<48 else 'direct' if lane==0 else 'recovered'


def simulator(core,plan,horizon):
    core.array(plan,'simulator');slots=set();at=-1
    for s in plan:
        core.exact(s,('at','slot','kind','zero','one'),'simulator rule')
        j=core.num(s['at'],'activation ordinal')
        need(at<=j<horizon,'simulator rule outside ordered horizon');at=j
        slot=s['slot'];core.token(slot,'unique operation slot')
        need(slot not in slots,'reused simulator slot');slots.add(slot)
        if s['kind']=='source':
            need(all(v in ('pending','refused','direct','recovered') for v in (s['zero'],s['one'])),'invalid simulator source reply')
        elif s['kind']=='generation':
            for k in ('zero','one'):core.hashref(s[k],'returned fixed-base public key')
        else:raise ValueError('unknown simulator rule')


def endpoint(core,item,o,horizon):
    core.exact(item,('id','weight','prefix','word','retained','partial','origin_sha256'),'stopped endpoint')
    core.token(item['id'],'endpoint ID');core.hashref(item['origin_sha256'],'endpoint provenance')
    need(core.num(item['weight'],'endpoint weight')>0,'nonpositive endpoint')
    core.array(item['prefix'],'measured public prefix')
    known=item['word'] is not None
    need((known and item['retained'] is None and item['partial'] is None) or
         (not known and type(item['retained']) is list and type(item['partial']) is dict),'incoherent partial cut')
    if not known:
        core.exact(item['partial'],('client','server'),'partial ordinary return')
        for v in item['partial'].values():core.hexb(v)
    word=core.array(item['word'] if known else item['retained'],'returned activation word')
    need(len(word)<=horizon,'physical horizon differs')
    for i,row in enumerate(word):
        core.exact(row,('address','signal','client','server','private'),'observed activation')
        yes=core.record_seen(word[:i],o['signal_on_record'])
        need(i<len(o['program']) and not(yes and o['stop_after_signal']),'activity after common observer stop')
        act=o['program'][i]['one' if yes else 'zero']
        raw={'action':act,'kind':'quiet',**{k:row[k] for k in ('client','server','private')}}
        need(core.key(core.observed_step(raw,act,yes))==core.key(row),'different public address or common signal')
    observed=[item['prefix'],word if known else None]
    val=core.test(o,item['prefix'],word) if known else 0
    return {'prefix':item['prefix'],'hist':word,'obs':observed,'known':known,'lo':val,'hi':val if known else 1,'weight':item['weight']}


def collect(core,rows,o,horizon):
    table={}
    for r in core.array(rows,'endpoint population'):
        x=endpoint(core,r,o,horizon);key=r['id']
        need(key not in table,'duplicate endpoint');table[key]=x
    return table


def simulation(plan,right):
    history=right['hist']
    return [None if s['at']>=len(history) else
            s['one' if s['at']>0 and history[s['at']-1]['signal']=='01' else 'zero'] for s in plan]


def traces(core,plan,left,right,samples):
    core.array(samples,'source and generation witnesses')
    need(len(samples)==len(plan),'native sample schedule has wrong width')
    result=[]
    for slot,data in zip(plan,samples,strict=True):
        i=slot['at']
        need((data is not None)==(i<len(left['hist'])),'missing native operation or data after stop')
        if data is None:continue
        if slot['kind']=='source':lhs=pool(data,core)
        else:core.hashref(data,'original returned public key');lhs=data
        if (core.key(left['prefix'])!=core.key(right['prefix']) or i>=len(right['hist'])
                or core.key(left['hist'][:i])!=core.key(right['hist'][:i])):continue
        signal=i>0 and right['hist'][i-1]['signal']=='01'
        result.append({'kind':slot['kind'],'slot':slot['slot'],'left':lhs,'right':slot['one' if signal else 'zero']})
    return result


def manifest(core,observer,program,projection,exclude,evidence):
    # This identifier also enters the ORIGINAL #564 priced row subject.
    return core.hashed(['one stopped-source comparison v1',observer,program,projection,exclude,evidence])


def subjects(core,work,cert):
    # These bind the same finite implementation and marginal data on both sides.
    return {'simulator':core.hashed(['previous public signal, version 1',cert['program']]),
            'observer':core.hashed(work['observer']),
            'source_laws':core.hashed([cert['reached'],cert['final'],cert['source_evidence']]),
            'time_and_address_projection':core.hashed(['complete #577 rounds, both exact prefixes, no elapsed time',work['selection']]),
            'row_association':core.hashed([core.hashed(work),cert['links'],cert['rows']])}


def evaluate(root,work,cert,prices=None):
    core,risk,parents_=parents(root)
    # The public entry always computes #575 itself. Only the private worker accepts
    # an already generated report in the repeated, fixed-workload regression suite.
    report=core.evaluate(root,work,prices)
    return _evaluate(root,work,cert,report)


def _evaluate(root,work,cert,report):
    core,risk,pins=parents(root);o=work['observer'];h=work['selection']['horizon']['suffix_rounds'];total=report['common_weight']
    core.exact(cert,('schema','workload_sha256','program','source_evidence','reached','final','links','rows','entropy'),'combined certificate')
    need(cert['schema']=='stopped-entropy-application/v1' and cert['workload_sha256']==core.hashed(work),'different original workload')
    core.hashref(cert['source_evidence'],'source/endpoint/population correspondence')
    plan=cert['program'];simulator(core,plan,h)
    xs=collect(core,cert['reached'],o,h);items=[]
    for row in cert['final']:
        need(type(row) is dict and 'simulator_returns' in row,'missing final source outputs')
        items.append({k:v for k,v in row.items() if k!='simulator_returns'})
    ys=collect(core,items,o,h)
    for row in cert['final']:
        need(core.key(row['simulator_returns'])==core.key(simulation(plan,ys[row['id']])),
             'final endpoint did not run common simulator through its own cut')
    def scale(tbl):
        n=sum(x['weight'] for x in tbl.values());need(n>0 and total%n==0,'endpoint law does not refine to original common mass');return total//n
    ls,rs=scale(xs),scale(ys)
    banks={x['id']:core.bank(x,o,h) for x in work['banks']}
    bank_weights={t['bank']:report['target_scale']*t['weight'] for t in work['target']}
    links={};bank_mass=Counter();reached_mass=Counter()
    for z in core.array(cert['links'],'independent model-to-participant coupling'):
        core.exact(z,['bank','reached','weight'],'model-to-participant link')
        k=(z['bank'],z['reached']); n=core.num(z['weight'],'link weight')
        need(k[0] in bank_weights and k[1] in xs and k not in links and n>0,'unknown/duplicate model link');links[k]=n
        bank_mass[k[0]]+=n;reached_mass[k[1]]+=n
    need(bank_mass==bank_weights and reached_mass=={k:x['weight']*ls for k,x in xs.items()},'wrong independently specified #577 link marginal')
    pop=cert['entropy']
    need(pop['profile']==report['profile'] and pop['fixed_subjects']==subjects(core,work,cert),'entropy law has different simulator, observer, or row association')
    domain=manifest(core,o,plan,pop['source_projection'],pop['exclude_repeats'],cert['source_evidence'])
    need(work['association']['common_coarse_observer']==domain and
         work['workload']['association']['one_common_feasible_driver_and_observer']==domain,
         'source projection or exclusion differs from original priced driver and observer')
    raw=risk.evaluate(pop,pins[RISK]['images']); need(raw['weight']==total,'entropy law has different denominator')
    entropy={z['ticket']:z for z in pop['rows']}
    need(all(z['active'] is True and z['weight']>0 for z in entropy.values()),'selective entropy activation or zero support')
    cells={core.hashed(z):z for z in report['cells']}
    packet={z['id']:z for z in core.libraries(root)[0].prepare(root,work['workload']).arms['dummy']['rows']}
    # Independent complete laws are declared before the row check. No branch,
    # risk set or causal prefix is reweighted after the first discrepancy.
    cs=Counter();lsums=Counter();ends=Counter();tickets=set();paid=Counter();separate=Counter();masked=Counter()
    for z in core.array(cert['rows'],'common transport'):
        core.exact(z,('ticket','cell','reached','end','weight','native'),'fine coupled row')
        i=z['ticket'];u=z['cell'];xid=z['reached'];yid=z['end'];w=core.num(z['weight'],'coupled weight')
        need(i in entropy and i not in tickets and w==entropy[i]['weight'] and u in cells and yid in ys,'different finite ticket ID, weight or cell')
        c=cells[u];link=(c['target'],xid)
        need(link in links,'participant link did not continue this exact issued bank')
        tickets.add(i);cs[u]+=w;lsums[link]+=w;ends[yid]+=w
        x=xs[xid];y=ys[yid];b=banks[c['target']]
        ev=traces(core,plan,x,y,z['native'])
        need(core.key(ev)==core.key(entropy[i]['events']),'stopped entropy witness differs from the online simulator or actual collector')
        single=risk.evaluate({**pop,'declared_weight':w,'rows':[entropy[i]]},pins[RISK]['images'])
        cause=next((k for k,n in single['first'].items() if n),None)
        active=c['class']=='matched' and packet[c['packet']]['first_refusal'] is None
        model=c['different'];execution=not x['known'] or core.key(x['obs'])!=core.key([b['prefix'],b['history']])
        final=not x['known'] or not y['known'] or core.key(x['obs'])!=core.key(y['obs'])
        need(active or not(model or execution or final),'already refused or unmatched ticket changed or became unknown')
        for tag,flag in [('model',model),('execution',execution),('entropy',cause is not None),('final_observed_or_unknown',final)]:
            if flag:separate[tag]+=w
        if cause:masked[cause]+=w
        first=None if not active else 'model' if model else 'execution' if execution else cause or ('unexplained_or_unknown' if final else None)
        if first:paid[first]+=w
    need(cs=={k:v['weight'] for k,v in cells.items()} and lsums==links and ends=={k:y['weight']*rs for k,y in ys.items()}
         and tickets==entropy.keys(),'lost original cell, model link, final-endpoint marginal or entropy ticket')
    need(all(masked[k]==n for k,n in raw['first'].items()),'first-cause buckets lost mass')
    U=sum(paid.values());base=report['application'];cap=None
    lo=rs*sum(v['weight']*v['lo'] for v in ys.values());hi=rs*sum(v['weight']*v['hi'] for v in ys.values())
    left=report['source_scale']*report['ordinary_accepts']['left']
    ref=report['source_scale']*report['ordinary_accepts']['right']
    need(max(ref-lo,hi-ref)<=U,'reached same-observer votes exceed union')
    if base:
        c=base['parent_original_gap_tickets']*report['source_scale'];value=min(total,c+U)
        need(max(left-lo,hi-left)<=value,'full priced ordinary-to-terminal gap exceeds bound')
        cap={'ordinary_cost_common_tickets':c,'gap_common_tickets':value,'fair_guess_upper':str(Fraction(total+value,2*total))}
    return {'profile':report['profile'],'selected_game_sha256':report['selected_game_sha256'],'subject_sha256':core.hashed([work,cert]),
            'common_weight':total,'initial_refusal_counts':report['first_refusal_weight'],'device_accepts':left,
            'reference_accepts':ref,'final_accepts_interval':[lo,hi],'raw_parent_fees':dict(separate),
            'raw_entropy':raw,'disjoint_fees':dict(paid),'new_union_tickets':U,'application':cap,'production_epsilon':None}


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__);cli.add_argument('workload',type=Path);cli.add_argument('certificate',type=Path)
    cli.add_argument('--prices',type=Path);cli.add_argument('--sources',type=Path,default=HERE.parents[1])
    a=cli.parse_args()
    try:
        read=parents(a.sources)[0].libraries(a.sources)[0].read
        out=evaluate(a.sources,read(a.workload),read(a.certificate),read(a.prices) if a.prices else None)
    except (ValueError,TypeError,KeyError,OSError) as e:cli.exit(2,str(e)+'\n')
    print(json.dumps(out,sort_keys=True,indent=2))
