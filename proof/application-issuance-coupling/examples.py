"""Finite synthetic regression laws; all counts are exact integer weights."""
from collections import Counter
from itertools import product


def table(rows, label):
    counts = Counter()
    for path, weight in rows:
        counts[label(path)] += weight
    return counts


def layer(left, right, before, after, forget):
    def signed(label):
        a, b = table(left, label), table(right, label)
        return {x: a[x] * b.total() - b[x] * a.total() for x in a.keys() | b.keys()}
    older, newer = signed(before), signed(after)
    changes = {x: abs(value) for x, value in newer.items()
               if (value > 0) != (older.get(forget(x), 0) > 0) and value != 0}
    assert sum(changes.values()) == sum(max(0, v) for v in newer.values()) - sum(max(0,v) for v in older.values())
    return changes


def audit(left, right):
    # Each event is the reached (public query, normalized return). Empty
    # strings in examples model ordinary typed labels, never signed documents.
    horizon = max((len(path) for path, _ in left+right), default=0)
    schedule = returns = 0
    by_depth = []
    for k in range(horizon):
        def prefix(w):
            return w[:k]
        def query(w):
            return w[:k], w[k][0] if len(w)>k else None
        choice = layer(left, right, prefix, query, lambda p:p[0])
        feedback = layer(left, right, query, lambda w:w[:k+1], query)
        assert all(len(path)>k for path in feedback)
        a, b = sum(choice.values()), sum(feedback.values())
        by_depth.append((a,b))
        schedule += a
        returns += b
    a, b = table(left, lambda w:w), table(right,lambda w:w)
    signed = [a[w]*b.total()-b[w]*a.total() for w in a.keys()|b.keys()]
    optimum = sum(max(0,v) for v in signed)
    overlap = sum(min(a[w]*b.total(), b[w]*a.total()) for w in a.keys()|b.keys())
    assert optimum == schedule+returns == a.total()*b.total()-overlap
    if len(signed)<=9:
        assert max((sum(v for v,enabled in zip(signed,bits) if enabled)
                    for bits in product([False,True],repeat=len(signed))),default=0)==optimum
    return {"left_mass":a.total(),"right_mass":b.total(),"choice":schedule,"feedback":returns,
            "overlap":overlap,"variation_numerator":optimum,"by_depth":by_depth}


def examples():
    d=("A","Denied")
    m=("A","Missing")
    b=("B","Malformed")
    e=("B","Evidence")
    cases={
        "empty":([],[]),
        "same_law_different_weights":([((d,),2),((m,),2)],[((m,),9),((d,),1),((d,),8)]),
        "only_next_claim_differs":([((d,b),3)],[((d,m),5)]),
        "unequal_returns_shared_schedule":([((d,),3),((m,),1)],[((d,),1),((m,),3)]),
        "stop_after_shared_prefix":([((d,),1),((d,b),3)],[((d,),3),((d,b),1)]),
        "identical_per_round_marginals_disjoint_logs":([((d,b),1),((m,e),1)],[((d,e),1),((m,b),1)]),
        "different_conditional_feedback_zero_increment":([((d,b),6),((d,e),4),((m,),2)],
                                                        [((d,b),2),((d,e),2),((m,),8)]),
        "policy_changes_with_replies":([((d,),1),((m,b),3)],[((d,),3),((m,e),1)]),
        "zero_weights_long_paths":([((),0),((d,m,b,e),0)],[((d,),4)]),
    }
    output={name:audit(*pair) for name,pair in cases.items()}
    assert output["only_next_claim_differs"]["feedback"]==0
    assert output["stop_after_shared_prefix"]["feedback"]==0
    assert output["unequal_returns_shared_schedule"]["choice"]==0
    assert output["identical_per_round_marginals_disjoint_logs"]["variation_numerator"]==4
    assert output["different_conditional_feedback_zero_increment"]["by_depth"][1]==(0,0)
    # Exhaust all 0/1-weight laws on a prefix, an extended prefix and a different
    # first reply; compare every Boolean complete-log test to the decomposition.
    words=((),(d,),(m,),(d,b),(d,e))
    laws=[list(zip(words,weights)) for weights in product(range(2),repeat=len(words))]
    for first in laws:
        for second in laws:
            audit(first,second)
    return {"synthetic_named_cases":output,"exhaustive_pairs":len(laws)**2}
