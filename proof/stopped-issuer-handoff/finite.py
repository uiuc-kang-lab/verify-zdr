"""Exact finite integer accounting for a reached issuer/prelude and its stopped continuation.

All labels, configuration keys, and public seeds must be hashable and type-stable. The
caller supplies joint rows and its own source emitters. A key must identify every input
used by the continuation (including its strategy, protected state and coins).
"""
from collections import Counter
from dataclasses import dataclass

@dataclass(frozen=True)
class Item:
    token: object
    terminal: bool=False

@dataclass(frozen=True)
class Cut:
    seen: tuple
    by_rule: bool
    terminal: bool
    def done(self):return self.by_rule or self.terminal

@dataclass(frozen=True)
class Ticket:
    issuer: tuple
    seed: object
    prelude: tuple
    live: object=None

def scan(seed, rule, items, previous=None):
    c=previous if previous is not None else Cut((),rule(seed,()),False)
    if type(c.by_rule) is not bool:raise ValueError("rule must return a boolean")
    if c.done():return c
    for item in items:
        if type(item) is not Item or type(item.terminal) is not bool:raise ValueError("invalid public item")
        seen=c.seen+(item,)
        c=Cut(seen,rule(seed,seen),item.terminal)
        if type(c.by_rule) is not bool:raise ValueError("rule must return a boolean")
        if c.done():break
    return c

def histogram(rows,label):
    out=Counter()
    for t,m in rows:
        if type(m) is not int or m<0:raise ValueError("weights must be nonnegative integers")
        out[label(t)]+=m
    return out

def signed(left,right,label):
    a=histogram(left,label);b=histogram(right,label)
    return {v:a[v]*b.total()-b[v]*a.total() for v in a.keys()|b.keys()}

def variation(counts):
    return sum(max(0,x) for x in counts.values())

def gain(left,right,base,fine,forget):
    bigger=signed(left,right,fine);old=signed(left,right,base)
    if any(forget(fine(t))!=base(t) for t,_ in left+right):raise ValueError("invalid finite refinement")
    gains={k:abs(x) for k,x in bigger.items() if x and (x>0)!=(old[forget(k)]>0)}
    assert sum(gains.values())==variation(bigger)-variation(old)
    return gains

def evaluate(left,right,issuer_items,issuer_rule,pre_items,rule,suffix=None):
    """Omit suffix to compute the bound before executing any application continuation."""
    left=list(left);right=list(right)
    raw=lambda t:t.issuer
    def issuer_cut(w):return scan(None,issuer_rule,issuer_items(w))
    def logged(t):return issuer_cut(t.issuer)
    def prefix(t):return t.seed,scan(t.seed,rule,pre_items(t.prelude))
    def checkpoint(t):return logged(t),prefix(t)
    def kept(t):
        c=checkpoint(t)
        return c,None if c[1][1].done() or t.live is None else (t.prelude,t.live)
    claims=feedback=0
    for i in range(max((len(t.issuer) for t,_ in left+right),default=0)):
        def prior(t):return t.issuer[:i]
        def choice(t):return t.issuer[:i],(t.issuer[i][0],) if len(t.issuer)>i else ()
        def piece(t):return t.issuer[:i+1]
        claims+=sum(gain(left,right,prior,choice,lambda y:y[0]).values())
        feedback+=sum(gain(left,right,choice,piece,lambda w:(w[:i],(w[i][0],) if len(w)>i else ())).values())
    hidden=sum(gain(left,right,logged,raw,issuer_cut).values())
    setup=sum(gain(left,right,logged,checkpoint,lambda c:c[0]).values())
    residual=gain(left,right,checkpoint,kept,lambda z:z[0])
    assert all(not z[0][1][1].done() for z in residual)
    protected=sum(residual.values())
    bound=claims+feedback-hidden+setup+protected
    ans=dict(denominator=sum(m for _,m in left)*sum(m for _,m in right),claims=claims,responses=feedback,
             issuer_erased=hidden,setup=setup,protected=protected,prefix_upper=bound)
    if suffix is None:return ans
    def resume(z):
        c,configuration=z
        seed,partial=c[1]
        if configuration is None:return seed,partial
        pre,q=configuration
        return seed,scan(seed,rule,suffix(pre,q),partial)
    def final(t):return resume(kept(t))
    def joint(t):return checkpoint(t),final(t)
    open_gain=sum(gain(left,right,checkpoint,joint,lambda z:z[0]).values())
    forgotten=sum(gain(left,right,final,joint,lambda z:z[1]).values())
    actual=variation(signed(left,right,final))
    assert open_gain<=protected and actual==claims+feedback-hidden+setup+open_gain-forgotten
    return {**ans,"continuation":open_gain,"boundary_erased":forgotten,"actual":actual}
