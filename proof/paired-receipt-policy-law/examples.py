"""Exact finite ticket enumeration on the two separately recorded socket profiles."""
from collections import Counter
from fractions import Fraction
from fixture import ARMS, CASES, require


def choose(ticket, weights):
    for name,m in zip(CASES,weights):
        if ticket<m:
            return name
        ticket-=m
    raise ValueError('ticket exceeds declared distribution')


def cut(w, rule):
    seen=[]
    stop=rule(())
    end=False
    for item in w:
        if stop or end:
            break
        seen.append(item)
        stop=rule(tuple(seen))
        end=item[1]
    return tuple(seen),stop,end


def measure(paths,weights,rule):
    return Counter(cut(paths[choose(i,weights)],rule) for i in range(sum(weights)))


def numerator(left,right,L,R):
    return sum(max(left[k]*R-right[k]*L,0) for k in left.keys()|right.keys())


def examples(words):
    l,r=(5,3,2),(2,8,10)
    L,R=sum(l),sum(r)
    cross=[x*R-y*L for x,y in zip(l,r)]
    overlap=[min(x*R,y*L) for x,y in zip(l,r)]
    arms=[words[cpu] for cpu,_ in ARMS]
    length=max(len(w) for a in arms for w in a.values())
    h=arms[0][CASES[0]][:16]
    positive={arms[0][key][16] for key,d in zip(CASES,cross) if d>0}
    answers=[]
    for limit in range(length+2):
        rule=lambda seen:len(seen)>=limit
        left,right=[measure(a,q,rule) for a,q in zip(arms,(l,r))]
        n=numerator(left,right,L,R)
        witness=lambda c:len(c[0])>16 and c[0][16] in positive
        hit=R*sum(v for c,v in left.items() if witness(c))-L*sum(v for c,v in right.items() if witness(c))
        require(hit==n==(0 if limit<=16 else 80),'stopped distinguishing law differs')
        nonempty=left.keys() | right.keys()
        require(len(nonempty)==(1 if limit<=16 else 3),'unexpected observed partition')
        answers.append(n)
    # A public rule may decide on actual content instead of the clock.
    adaptive={}
    for label,rule in [('count32',lambda h:bool(h) and h[-1][0][1:] == ('available',b'',32)),
                       ('peer_eof',lambda h:bool(h) and h[-1][0][1]=='eof')]:
        a,b=[measure(p,q,rule) for p,q in zip(arms,(l,r))]
        adaptive[label]=numerator(a,b,L,R)
    require(adaptive=={'count32':0,'peer_eof':80},'wrong adaptive cut')
    prefix1=lambda x:len(x)>=1
    tagged=[{name:((((2,'announced-policy',name.encode(),0),False),)+w) for name,w in group.items()} for group in arms]
    early=[measure(a,q,prefix1) for a,q in zip(arms,(l,r))]
    disclosed=[measure(a,q,prefix1) for a,q in zip(tagged,(l,r))]
    before,after=numerator(*early,L,R),numerator(*disclosed,L,R)
    require((before,after)==(0,80),'early policy label failed to change the test')
    # Changing representation units alone preserves a probability law.
    same=[measure(p,q,lambda _:False) for p,q in zip(arms,((1,2,3),(2,4,6)))]
    require(numerator(*same,6,12)==0,'proportional weights changed the law')
    require(h==arms[1][CASES[0]][:16] and len({p[16] for p in arms[0].values()})==3,'different fork')
    f=Fraction(max(answers),L*R)
    return {'order':list(CASES),'left_tickets':list(l),'right_tickets':list(r),
            'cross_products':cross,'full_denominator':L*R,'common_subpopulation_tickets':overlap,
            'common_prefix_gap_numerator':before,'live_numerator':max(answers),
            'live_gap_reduced':[f.numerator,f.denominator],'stop_limits_checked':len(answers),
            'adaptive_rule_numerators':adaptive,'premature_announcement_at_first_event':[before,after],
            'proportional_weights_unstopped_numerator':0}
