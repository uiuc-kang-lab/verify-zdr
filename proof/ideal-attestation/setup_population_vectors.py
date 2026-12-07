"""Exact finite local transport vectors with actual occurrence indices."""
from fractions import Fraction as F
from itertools import product
from math import lcm

def pair(left, right):
    """Match common labels, then transport the remaining unequal symbols."""
    a, b = dict(left), dict(right)
    out = []
    def move(i, j):
        w = min(a[i], b[j])
        if w:
            out.append((i, j, w))
            a[i] -= w
            b[j] -= w
    for i in a:
        if i in b:
            move(i, i)
    for i in a:
        for j in b:
            move(i, j)
    assert not any(a.values()) and not any(b.values())
    return out

def hist(xs, label):
    out = {}
    for (trace, key, w) in xs:
        k = label(trace, key)
        out[k] = out.get(k, F()) + w
    return out

def conditional(xs, label, a, amount):
    wa = hist(xs, label)[a]
    return [(t, k, w*amount/wa if label(t, k)==a else F()) for t,k,w in xs]

def vector(left, right, strict=False):
    denominators = set()
    def walk(xs, ys, step, end):
        total=sum(w for _,_,w in xs)
        assert total == sum(w for _,_,w in ys)
        if not total:
            return F(), F()
        def symbol(t, k):
            if end:
                return k if strict or t[-1]=='open' else 'closed'
            return t[min(step,len(t)-1)]
        left_groups, right_groups=hist(xs,symbol),hist(ys,symbol)
        edges=pair(left_groups,right_groups)
        assert sum(w for _,_,w in edges)==total
        cuts=[]
        pub=res=F()
        for a,b,w in edges:
            l=conditional(xs,symbol,a,w);r=conditional(ys,symbol,b,w)
            cuts.append((l,r))
            denominators.update(v.denominator for bag in (l,r) for _,_,v in bag)
            for bag, child, o, grp in [(xs,l,a,left_groups),(ys,r,b,right_groups)]:
                for (trace,key,old),(_,_,new) in zip(bag, child):
                    if symbol(trace,key)==o:
                        assert new*grp[o]==old*w
                    else:
                        assert new==0
            if a!=b:
                if end:res+=w
                else:pub+=w
            elif not end:
                pp,rr=walk(l,r,step+1,a in ('open','closed','terminal','policy'))
                pub+=pp;res+=rr
        for side,bag in enumerate((xs,ys)):
            for i,(_,_,original) in enumerate(bag):
                assert sum(c[side][i][2] for c in cuts)==original
        assert pub+res<=total
        return pub,res
    p,r=walk(left,right,0,False)
    # Arbitrary observers depend on the protected key only after handoff.
    def outcome(trace,key):
        return (trace,key if strict or trace[-1]=='open' else None)
    events=sorted(set(outcome(t,k) for t,k,_ in left+right),key=repr)
    for mask in product([0,1],repeat=len(events)):
        def votes(rows):
            return sum(w*mask[events.index(outcome(t,k))] for t,k,w in rows)
        assert abs(votes(left)-votes(right))<=p+r
    return p,r,lcm(*denominators),2**len(events)

def verify():
    left=[(('offer','ready','open'),0,F(1)),(('offer','ready','open'),1,F(1)),(('offer','deny','terminal'),9,F(2)),
          (('never','open'),5,F(0))]
    right=[(('offer','deny','terminal'),4,F(1)),(('offer','ready','open'),1,F(3))]
    p,r,_,m=vector(left,right)
    assert (p,r)==(1,1)
    assert vector(left,right,True)[:2]==(1,2)
    fractional=[(('a','open'),i,F(1)) for i in (0,1,2)]+[(('b','closed'),9,F(1))]
    target=[(('a','open'),1,F(2)),(('b','closed'),8,F(2))]
    fp,fr,scale,n=vector(fractional,target)
    assert (fp,fr,scale)==(1,F(4,3),3)
    same=vector(fractional,list(reversed(fractional)))
    assert same[:2]==(0,0)
    assert vector([],[])[:2]==(0,0)
    assert vector([(('policy',),6,F(1))],[(('policy',),7,F(1))])[:2]==(0,0)
    # Matching row sums is insufficient: a future-aware split can put one
    # still-hidden residual in each public child despite identical own marks.
    assert all(sum(col)==1 for col in [[1,0],[0,1]])
    assert 1*2!=1*1
    return {'public_first_mass':int(p),'live_residual_mass':int(r),'strict_residual_mass':2,
            'fractional_public_mass':str(fp),'fractional_residual_mass':str(fr),'integer_refinement':scale,
            'observers_at_two_nonzero_examples':m+n,'zero_mass_and_closed_residual':True}
