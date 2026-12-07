"""Exact finite public-history conditioning, with explicit separate complete experiments."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product

BLOCKS = tuple(product(range(4), repeat=2))
A, B, STOP = ("first", "approved"), ("retry", "approved"), ("expired", "closed")
ROWS = ((0,A,2),(0,A,1),(1,A,1),(0,B,1),(1,B,4),(1,STOP,2),(1,A,0))
# Each of these rows is a separate measured-prefix coupling failure. The
# independently generated device outcomes keep both the state and the history.
BAD = (((0,A),(1,B),1),((1,STOP),(0,("rejected",)),1))


def suffix(key, public, raw, arm):
    if public[-1] != "approved":
        return ()
    k, j = raw
    # Only the challenger uses the hidden key. The local action conditions on
    # the whole public history despite two prefixes sharing their final token.
    query = int(public[0] == "retry")
    packet = key ^ query ^ int(k == 3)
    if arm in ("game1", "ideal") and k == 0:
        packet ^= 1
    first = (query, ("client", packet))
    if not packet:
        return (first,)
    second = (0, ("client", int(j != 2)))
    if arm == "real" and (k,j) == (1,1):
        second = (1, second[1])
    if arm == "ideal" and (k,j) == (2,0):
        second = (0, ("other client", 1))
    return (first, second)


def accepts(public, history):
    if not history:
        return int(public == STOP)
    return int(len(history) == 2 and history[1] == (0, ("client", 1)))


def actual(rows, arm):
    law = Counter()
    for key,public,weight in rows:
        for raw in BLOCKS:
            law[public, suffix(key,public,raw,arm)] += weight
    return sum(law.values()), sum(w*accepts(p,h) for (p,h),w in law.items())


def check(matched=ROWS, bad=BAD):
    source = (*matched, *((k,h,w) for (k,h),_,w in bad))
    target = (*matched, *((k,h,w) for _,(k,h),w in bad))
    real_mass, x = actual(source,"real")
    ideal_mass, y = actual(target,"ideal")
    assert real_mass == ideal_mass
    groups = defaultdict(Counter)
    for key,public,weight in matched:
        if public[-1] == "approved":
            groups[public][key] += weight
    left = right = packet = game0 = game1 = 0
    digest = []
    for public, keys in groups.items():
        w = sum(keys.values())*len(BLOCKS)
        if w == 0:
            continue
        # One public local row of unit mass; original challenger multiplicities.
        a = b = 0
        for key,weight in keys.items():
            for raw in BLOCKS:
                g0, g1 = (suffix(key,public,raw,g) for g in ("game0","game1"))
                a += weight*accepts(public,g0)
                b += weight*accepts(public,g1)
                left += weight*(suffix(key,public,raw,"real") != g0)
                right += weight*(suffix(key,public,raw,"ideal") != g1)
        correct, wrong = w-a+b, w-b+a
        # Stand-in conditional signed query bounds for this explicit finite
        # experiment, not estimates for the deployed packet primitives.
        rate = {A:Fraction(1,8), B:Fraction(1,4)}[public]
        assert Fraction(correct-wrong,2*w) <= rate and Fraction(wrong-correct,2*w) <= rate
        eps = min(w,(w*rate.numerator)//rate.denominator)
        packet += eps
        game0 += a
        game1 += b
        digest.append({"prefix":list(public),"key_weights":dict(sorted(keys.items())),"tickets":w,"g0":a,"g1":b,"epsilon":eps})
    mismatch = sum(w for _,_,w in bad)*len(BLOCKS)
    bound = mismatch+left+packet+right
    assert abs(game0-game1)<=packet and abs(x-y)<=bound
    return {"full_weight":real_mass,"source_accept":x,"ideal_accept":y,"prefix_mismatch":mismatch,
            "source_arm":left,"conditional_packet":packet,"ideal_arm":right,"total_bound":bound,"fibers":digest}


def vectors():
    joint = {(0,0):2,(1,1):2}
    independent = {(l,k):1 for l in range(2) for k in range(2)}
    for i in (0,1):
        for v in (0,1):
            assert sum(w for pair,w in joint.items() if pair[i]==v)==sum(w for pair,w in independent.items() if pair[i]==v)
    same=lambda rows:sum(w for (l,k),w in rows.items() if l==k)
    assert same(joint)==4 and same(independent)==2
    return {"mixed":check(),"no_matched_handoff":check(((0,STOP,2),(1,A,0)),BAD),
            "equal_marginal_counterexample":{"total":4,"true_joint_accept":same(joint),"product_accept":same(independent)}}
