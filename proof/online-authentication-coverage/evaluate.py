#!/usr/bin/env python3
"""Select a native public cohort before the next packet-game reply and score its completions."""
import argparse
from fractions import Fraction
from math import lcm
import json
from pathlib import Path
import runpy

HERE=Path(__file__).resolve().parent
OFF=runpy.run_path(str(HERE.parent/'optimal-authentication-coverage/evaluate.py'))
BASE=OFF['BASE']
POLICY=runpy.run_path(str(HERE/'policy.py'))
check=BASE['check']


def grouping(views,rows):
    groups={}
    for i,(view,row) in enumerate(zip(views,rows)):
        if row['weight']:
            groups.setdefault(view,[]).append(i)
    return sorted(groups.items(),key=lambda x:(x[0] is not None,x[0] or ''))


def public_views(law,native,game,side):
    rows=native if side=='native' else game
    if law['cut'][side]=='empty':
        return [None]*len(rows)
    check(law['cut'][side]=='request','unsupported public cut')
    views=[]
    for i,row in enumerate(rows):
        if not row['weight']:
            views.append(None)
            continue
        if side=='game':
            # The caller has already obtained this public SendI ciphertext.
            # Silent and accepted receives are deliberately never observed here.
            value=next((e[1][11] for e in row['events'] if e[0]=='SendI'),None)
            check(value is not None,'positive game atom does not reach its public request cut')
        else:
            calls=law['marginals']['native'][i]['calls']
            values=[next(r['event']['fields'][11] for r in call if r['source']=='client_send') for call in calls]
            check(bool(values) and all(v==values[0] for v in values),
                  'positive native atom lacks a common previously emitted request')
            value=values[0]
        views.append(value)
    return views


def useful(row,column):
    return (row['selected'] and not row['censored'] and not row['other']
            and all(h==column['events'] for h in row['histories']))


def cohorts(law):
    BASE['fields'](law,('marginals','cut'),'invalid online law')
    BASE['fields'](law['cut'],('native','game'),'invalid cut')
    ns,gs,a,b=OFF['populations'](law['marginals'])
    left=grouping(public_views(law,ns,gs,'native'),ns)
    right=grouping(public_views(law,ns,gs,'game'),gs)
    nw=[sum(ns[i]['weight'] for i in idx) for _,idx in left]
    gw=[sum(gs[j]['weight'] for j in idx) for _,idx in right]
    reward=[[Fraction(sum(ns[i]['weight']*gs[j]['weight'] for i in ni for j in gj if useful(ns[i],gs[j])),
                      nw[u]*gw[v]) for v,(_,gj) in enumerate(right)] for u,(_,ni) in enumerate(left)]
    return ns,gs,a,b,left,right,nw,gw,reward


def construct(law):
    _,_,a,b,left,right,nw,gw,reward=cohorts(law)
    x,alpha,beta=POLICY['transportation']([w*b for w in nw],[w*a for w in gw],reward)
    return {'rule':POLICY['make_rule'](x,[q for q,_ in left],[q for q,_ in right]),
            'native_prices':list(map(str,alpha)),'game_prices':list(map(str,beta))}


def validate_rule(rule,left,right,nw,gw,a,b):
    check(isinstance(rule,list) and len(rule)==len(right),'incomplete public policy')
    indices={view:i for i,(view,_) in enumerate(left)}
    by_game={view:j for j,(view,_) in enumerate(right)}
    x=[[0]*len(right) for _ in left];seen=set()
    for bucket in rule:
        BASE['fields'](bucket,('game_view','tickets','choices'),'invalid game bucket')
        view=bucket['game_view']
        check(view in by_game and view not in seen,'unknown or duplicate public bucket')
        seen.add(view);j=by_game[view]
        check(BASE['natural'](bucket['tickets']) and bucket['tickets']==a*gw[j],
              'public game prefix mass not preserved')
        check(isinstance(bucket['choices'],list),'invalid lottery choices')
        for choice in bucket['choices']:
            BASE['fields'](choice,('native_view','tickets'),'private or unsupported dispatch input')
            target=choice['native_view'];mass=choice['tickets']
            check(target in indices and BASE['natural'](mass) and mass>0,'invalid native cohort choice')
            i=indices[target]
            check(x[i][j]==0,'duplicate native cohort choice')
            x[i][j]=mass
    check(all(sum(row[j] for row in x)==a*gw[j] for j in range(len(right))),'incomplete game lottery')
    check(all(sum(row)==nw[i]*b for i,row in enumerate(x)),'native cohort marginal not preserved')
    return x


def certify(law,response,request,cert):
    ns,gs,a,b,left,right,nw,gw,reward=cohorts(law)
    BASE['fields'](cert,('rule','native_prices','game_prices'),'invalid causal certificate')
    x=validate_rule(cert['rule'],left,right,nw,gw,a,b)
    def prices(values,size):
        check(isinstance(values,list) and len(values)==size and all(type(x) is str for x in values),
              'incorrect public price vector')
        parsed=list(map(Fraction,values))
        check(all(p>=0 for p in parsed),'negative price')
        return parsed
    alpha=prices(cert['native_prices'],len(left));beta=prices(cert['game_prices'],len(right))
    check(all(alpha[i]+beta[j]>=r for i,row in enumerate(reward) for j,r in enumerate(row)),
          'dual price below conditional credit')
    attained=sum(x[i][j]*q for i,row in enumerate(reward) for j,q in enumerate(row))
    price=sum(w*b*p for w,p in zip(nw,alpha))+sum(w*a*p for w,p in zip(gw,beta))
    check(attained==price,'policy does not attain dual bound')

    # Score the actual fixed reservation once, without replacing an unmatched
    # terminal pair. Every successful edge retains that pair's original atoms.
    edges=[]
    for i,(_,native_rows) in enumerate(left):
        for j,(_,game_rows) in enumerate(right):
            if not x[i][j]:
                continue
            for z in native_rows:
                for k in game_rows:
                    if useful(ns[z],gs[k]):
                        mass=Fraction(x[i][j]*ns[z]['weight']*gs[k]['weight'],nw[i]*gw[j])
                        edges.append((z,k,mass))
    check(sum(m for _,_,m in edges)==attained,'wrong terminal coverage')
    scale=lcm(*(m.denominator for _,_,m in edges))
    original=law['marginals']
    association=[{'native':i,'game':j,'mass':int(m*scale)} for i,j,m in edges]
    weighted={**original,'native':[{**r,'weight':r['weight']*scale} for r in original['native']],
              'association':association}
    bound=BASE['evaluate'](weighted,response,request)
    check(bound['game_weight']==b and bound['matched_grid_mass']==attained*scale,'different game or credit')
    check(bound['native_incorrect_or_censored']%scale==0,'unscaled error count is not integral')
    selected=bound['selected_native_weight']//scale
    tickets=bound['native_failure_tickets_upper']//scale
    upper=Fraction(tickets,selected) if selected else None
    offline=OFF['evaluate'](original,response,request)
    check(attained<=offline['credit_grid_mass'],'online coverage exceeds the retrospective optimum')
    return {'online_credit_grid':str(attained),'optimal_dual_grid':str(price),
            'retrospective_credit_grid':offline['credit_grid_mass'],
            'attains_retrospective_credit':attained==offline['credit_grid_mass'],
            'covers_all_selected_mass':attained==selected*b,
            'retrospective_native_ticket_upper':offline['bound']['native_failure_tickets_upper'],'native_ticket_upper':tickets,
            'selected_probability_upper':str(upper) if upper is not None else None,
            'native_weight':a,'selected_native_weight':selected,'game_weight':b,
            'original_incorrect_or_censored':bound['native_incorrect_or_censored']//scale,
            'denominator_scale':scale,'scaled_association':association,'scaled_two_law_bound':bound,
            'public_native_cohorts':len(left),'public_game_cohorts':len(right)}


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    sub=cli.add_subparsers(dest='action',required=True)
    for name in ('solve','verify'):
        cmd=sub.add_parser(name)
        for k in ('law','response','request'):cmd.add_argument(k,type=Path)
        if name=='verify':cmd.add_argument('certificate',type=Path)
    d=sub.add_parser('decide');d.add_argument('rule',type=Path);d.add_argument('observed_json');d.add_argument('ticket',type=int)
    args=cli.parse_args()
    try:
        if args.action=='decide':
            out=POLICY['decide'](json.loads(args.rule.read_bytes()),json.loads(args.observed_json),args.ticket)
        else:
            law,response,request=(json.loads(p.read_bytes()) for p in (args.law,args.response,args.request))
            cert=construct(law) if args.action=='solve' else json.loads(args.certificate.read_bytes())
            out={'certificate':cert,'result':certify(law,response,request,cert)}
    except (ValueError,KeyError,TypeError,OSError,ZeroDivisionError) as e:
        cli.exit(1,str(e)+'\n')
    print(json.dumps(out,sort_keys=True,indent=2))
