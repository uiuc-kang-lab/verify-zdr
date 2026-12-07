#!/usr/bin/env python3
"""Backward induction for public reservations on a single pair of finite trials."""
import argparse
from collections import defaultdict
from fractions import Fraction
import json
from math import lcm
from pathlib import Path
import runpy

HERE=Path(__file__).resolve().parent
ONE=runpy.run_path(str(HERE.parent/'online-authentication-coverage/evaluate.py'))
BASE,OFF,POLICY=ONE['BASE'],ONE['OFF'],ONE['POLICY']
check=BASE['check']


def measurements(rounds,side):
    out=[]
    for step in rounds:
        BASE['fields'](step,('native','game'),'invalid public round')
        spec=step[side]
        check(isinstance(spec,dict) and set(spec) in ({'field'},{'field','labels'}),'invalid public measurement')
        field=spec['field']
        check(field in ('empty','request','response'),'unknown public measurement')
        labels=spec.get('labels')
        if 'labels' in spec:
            check(field!='empty' and isinstance(labels,dict) and all(type(v) is str for v in labels.values())
                  and all(type(k) is str for k in labels),'invalid public readout labels')
        out.append((field,labels))
    return out


def observed(law,native,game,side):
    tools=measurements(law['rounds'],side)
    rows=native if side=='native' else game
    paths=[]
    for i,row in enumerate(rows):
        if not row['weight']:
            paths.append(())
            continue
        if side=='native':
            calls=law['marginals']['native'][i]['calls']
            histories=[[(e['source'],e['event']['fields'][11]) for e in call] for call in calls]
            sites={'request':'client_send','response':'client_open'}
        else:
            histories=[[(e[0],e[1][11]) for e in row['events']]]
            sites={'request':'SendI','response':'SendR'}
        prefix=[];seen={};last=[-1]*len(histories)
        for field,labels in tools:
            if field=='empty':
                prefix.append(None)
                continue
            if field not in seen:
                values=[]
                for j,history in enumerate(histories):
                    found=next(((k,v) for k,(site,v) in enumerate(history) if site==sites[field]),None)
                    check(found is not None and found[0]>last[j],'missing or unordered public feedback')
                    last[j]=found[0];values.append(found[1])
                check(bool(values) and all(v==values[0] for v in values),'native calls disagree on public feedback')
                seen[field]=values[0]
            wire=seen[field]
            check(labels is None or wire in labels,'public token outside preannounced readout')
            prefix.append(wire if labels is None else labels[wire])
        paths.append(tuple(prefix))
    return paths


def prepare(law):
    BASE['fields'](law,('marginals','rounds'),'invalid public tree')
    check(isinstance(law['rounds'],list),'rounds must form a finite schedule')
    native,game,a,b=OFF['populations'](law['marginals'])
    return native,game,a,b,observed(law,native,game,'native'),observed(law,native,game,'game')


def groups(paths,indices,depth):
    classes=defaultdict(list)
    for i in indices: classes[paths[i][depth]].append(i)
    return sorted(classes.items(),key=lambda x:(x[0] is not None,x[0] or ''))


def run(law,response,request,certificate=None,fixed_rule=None):
    native,game,a,b,nt,gt=prepare(law)
    horizon=len(law['rounds'])
    supplied={}
    check(certificate is None or fixed_rule is None,'choose a certificate or a fixed policy')
    submitted=certificate if certificate is not None else fixed_rule
    if submitted is not None:
        check(isinstance(submitted,list),'invalid policy certificate')
        fields=('native_prefix','game_prefix','rule') if fixed_rule is not None else (
            'native_prefix','game_prefix','rule','native_prices','game_prices')
        for entry in submitted:
            BASE['fields'](entry,fields,'invalid public node')
            u,w=entry['native_prefix'],entry['game_prefix']
            check(isinstance(u,list) and isinstance(w,list) and len(u)==len(w)<=horizon
                  and all(v is None or type(v) is str for v in u+w),'invalid public prefix sequence')
            key=tuple(u),tuple(w)
            check(key not in supplied,'duplicate public-history policy')
            supplied[key]=entry
    nodes={};leaves={};order=[]

    def terminal(ni,gj,nw,gw):
        return Fraction(sum(native[i]['weight']*game[j]['weight'] for i in ni for j in gj
                            if ONE['useful'](native[i],game[j])),nw*gw)

    def visit(np,gp,ni,gj):
        key=(np,gp);depth=len(np)
        nw=sum(native[i]['weight'] for i in ni);gw=sum(game[j]['weight'] for j in gj)
        if depth==horizon:
            val=terminal(ni,gj,nw,gw)
            leaves[key]=(ni,gj,nw,gw,val)
            return
        ls=groups(nt,ni,depth);rs=groups(gt,gj,depth)
        nchild=[sum(native[i]['weight'] for i in ids) for _,ids in ls]
        gchild=[sum(game[j]['weight'] for j in ids) for _,ids in rs]
        children=[[(np+(v,),gp+(w,)) for w,_ in rs] for v,_ in ls]
        def continuation(child):
            return leaves[child][4] if depth+1==horizon else nodes[child]['value']
        gains=[[continuation(child) for child in row] for row in children]
        if submitted is None:
            x,l,r=POLICY['transportation']([z*gw for z in nchild],[z*nw for z in gchild],gains)
            rule=POLICY['make_rule'](x,[v for v,_ in ls],[w for w,_ in rs])
            record={'native_prefix':list(np),'game_prefix':list(gp),'rule':rule,
                    'native_prices':list(map(str,l)),'game_prices':list(map(str,r))}
        else:
            check(key in supplied,'missing public-history policy')
            record=supplied[key]
        x=ONE['validate_rule'](record['rule'],ls,rs,nchild,gchild,nw,gw)
        def prices(name,size):
            v=record[name]
            check(isinstance(v,list) and len(v)==size and all(type(p) is str for p in v),'invalid continuation price')
            z=list(map(Fraction,v));check(all(p>=0 for p in z),'negative continuation price')
            return z
        val=sum(x[i][j]*p for i,row in enumerate(gains) for j,p in enumerate(row))/(nw*gw)
        l=[];r=[]
        if fixed_rule is None:
            l=prices('native_prices',len(ls));r=prices('game_prices',len(rs))
            check(all(l[i]+r[j]>=gain for i,row in enumerate(gains) for j,gain in enumerate(row)),
                  'conditional price ignores a future branch')
            price=sum(z*p for z,p in zip(nchild,l))/nw+sum(z*p for z,p in zip(gchild,r))/gw
            check(val==price,'local policy fails to attain its continuation bound')
        nodes[key]={'node':record,'children':children,'x':x,'nw':nw,'gw':gw,'lc':nchild,'rc':gchild,
                    'l':l,'r':r,'value':val,'gains':gains}
        order.append(record)

    root=((),())
    # Materialize distinct public prefixes once per side per depth. Pair the
    # prefixes even if the final policy gives a pair probability zero.
    nlevels=[{():[i for i,row in enumerate(native) if row['weight']]}]
    glevels=[{():[j for j,row in enumerate(game) if row['weight']]}]
    for depth in range(horizon):
        for levels,paths in ((nlevels,nt),(glevels,gt)):
            children={prefix+(label,):ids for prefix,old in levels[-1].items()
                      for label,ids in groups(paths,old,depth)}
            levels.append(children)
    for depth in range(horizon,-1,-1):
        for np,ni in nlevels[depth].items():
            for gp,gj in glevels[depth].items():
                visit(np,gp,ni,gj)
    value=nodes[root]['value'] if horizon else leaves[root][4]
    if submitted is not None:check(nodes.keys()==supplied.keys(),'unknown or hidden policy history')

    # Replay the winning policy forward; preserve every terminal atom, including failures.
    reach={root:Fraction(1)}
    for d in range(horizon):
        for np in nlevels[d]:
            for gp in glevels[d]:
                key=(np,gp);node=nodes[key];prob=reach[key]
                for i,row in enumerate(node['children']):
                    for j,child in enumerate(row):
                        reach[child]=prob*node['x'][i][j]/(node['nw']*node['gw'])
    used_native=[Fraction(0)]*len(native);used_game=[Fraction(0)]*len(game);edges=[]
    for key,(ni,gj,nw,gw,_) in leaves.items():
        for i in ni:
            for j in gj:
                joint=reach[key]*native[i]['weight']*game[j]['weight']/(nw*gw)
                used_native[i]+=joint;used_game[j]+=joint
                if joint and ONE['useful'](native[i],game[j]):edges.append((i,j,joint*a*b))
    check(all(p==Fraction(row['weight'],a) for p,row in zip(used_native,native)) and
          all(p==Fraction(row['weight'],b) for p,row in zip(used_game,game)), 'complete atom marginals changed')
    check(sum(s for _,_,s in edges)==value*a*b,'forward and backward scores disagree')

    # Produce the integral representation checked by the horizon induction.
    unit=lcm(*(Fraction(z,node['nw']*node['gw']).denominator for node in nodes.values()
               for row in node['x'] for z in row))
    weight=lcm(*([v.denominator for _,_,_,_,v in leaves.values()]+
                  [p.denominator for node in nodes.values() for p in [node['value'],*node['l'],*node['r']]]))
    def integer(x):
        v=Fraction(x);check(v.denominator==1,'invalid integer lift');return v.numerator
    for _,_,_,_,leaf in leaves.values():
        integer(weight*leaf)
    for (np,gp),node in nodes.items():
        h=horizon-len(np);mul=weight*unit**(h-1);total=node['nw']*node['gw']
        flows=[[integer(Fraction(z*unit,total)) for z in row] for row in node['x']]
        left=[integer(Fraction(c*unit,node['nw'])) for c in node['lc']]
        right=[integer(Fraction(c*unit,node['gw'])) for c in node['rc']]
        l=[integer(p*mul) for p in node['l']];r=[integer(p*mul) for p in node['r']]
        gains=[[integer(g*mul) for g in row] for row in node['gains']]
        target=integer(node['value']*mul*unit)
        check(all(sum(row)==left[i] for i,row in enumerate(flows)) and
              all(sum(row[j] for row in flows)==y for j,y in enumerate(right)),'invalid lifted policy')
        check(target==sum(flows[i][j]*g for i,row in enumerate(gains) for j,g in enumerate(row)),
              'invalid lifted continuation value')
        if fixed_rule is None:
            check(all(g<=l[i]+r[j] for i,row in enumerate(gains) for j,g in enumerate(row))
                  and target==sum(p*c for p,c in zip(l,left))+sum(p*c for p,c in zip(r,right)),
                  'invalid lifted Bellman certificate')

    scale=lcm(*(s.denominator for _,_,s in edges))
    original=law['marginals']
    weighted={**original,'native':[{**row,'weight':row['weight']*scale} for row in original['native']],
              'association':[{'native':i,'game':j,'mass':int(s*scale)} for i,j,s in edges]}
    bound=BASE['evaluate'](weighted,response,request)
    check(bound['game_weight']==b and bound['matched_grid_mass']==value*a*b*scale,'different cost population')
    retrospective=OFF['evaluate'](original,response,request)
    selected=bound['selected_native_weight']//scale
    upper=bound['native_failure_tickets_upper']//scale
    check(value*a*b<=retrospective['credit_grid_mass'],'online score exceeds retrospective optimum')
    result={'horizon':horizon,'public_decision_nodes':len(nodes),'paired_terminal_prefixes':len(leaves),
            'credit_grid':str(value*a*b),'credit_probability':str(value),'optimality_certified':fixed_rule is None,
            'retrospective_credit_grid':retrospective['credit_grid_mass'],'native_ticket_upper':upper,
            'selected_probability_upper':str(Fraction(upper,selected)) if selected else None,
            'native_scale':scale,'integer_transition_unit':unit,'integer_reward_unit':weight,
            'scaled_two_law_bound':bound,'game_weight':b,'native_weight':a}
    rule=[{k:n[k] for k in ('native_prefix','game_prefix','rule')} for n in order]
    dispatcher={'game_readouts':[step['game'] for step in law['rounds']],'nodes':rule}
    return {'certificate':order if fixed_rule is None else None,'rule':rule,'dispatcher':dispatcher,'result':result}


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    for name in ('law','response','request'):cli.add_argument(name,type=Path)
    formats=cli.add_mutually_exclusive_group();formats.add_argument('--certificate',type=Path)
    formats.add_argument('--assess-rule',type=Path)
    args=cli.parse_args()
    try:
        data=[json.loads(p.read_bytes()) for p in (args.law,args.response,args.request)]
        ans=run(*data,json.loads(args.certificate.read_bytes()) if args.certificate else None,
                json.loads(args.assess_rule.read_bytes()) if args.assess_rule else None)
    except (ValueError,TypeError,KeyError,OSError,ZeroDivisionError) as exc:cli.exit(1,str(exc)+'\n')
    print(json.dumps(ans,sort_keys=True,indent=2))
