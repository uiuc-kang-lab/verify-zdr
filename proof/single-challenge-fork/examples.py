"""Independent exact enumeration of finite conditional draws; labels represent opaque statements."""
from fractions import Fraction as F
from itertools import product
from math import lcm


def evaluate(branches):
    """Branch tuple = (prefix weight, prior messages, [(nonce, raw message or None, weight)])."""
    positive = [(w, archive, rows) for w, archive, rows in branches if w]
    denominator = lcm(*(sum(w for _, _, w in rows) for _, _, rows in positive))
    outer = sum(w for w, _, _ in positive)
    slots = max(len(archive) for _, archive, _ in positive)
    one = outside = pairs = cap = 0
    for prefix_weight, archive, rows in positive:
        subtotal = sum(w for _, _, w in rows)
        assert subtotal and denominator % subtotal == 0
        refined = [(n, m, w * (denominator // subtotal)) for n, m, w in rows]
        credited = [(n, m, w) for n, m, w in refined if m is not None and m in archive]
        one += prefix_weight * sum(w for _, _, w in credited)
        outside += prefix_weight * sum(w for _, m, w in refined if m is not None and m not in archive)
        cap = max([cap] + [sum(w for n, _, w in credited if n == x) for x, _, _ in credited])
        pairs += prefix_weight * sum(v*w for (n, msg, v), (j, other, w) in product(credited, repeat=2)
                                     if msg == other and n != j)
    assert one*one <= outer*slots*(cap*one+pairs)
    return {'single_total': outer*denominator, 'pair_total': outer*denominator**2, 'slots': slots,
            'credited': one, 'outside': outside, 'compare': pairs, 'nonce_cap': cap,
            'prefix_total': outer, 'draw_total': denominator}


def run():
    if not __debug__:
        raise ValueError("example checks need Python assertions enabled")
    # For one attempt and no repeated challenge on a single execution, two independent
    # continuations find a same-statement/different-nonce pair with probability 3/4.
    same = evaluate([(1, ['opaque'], [(n, 'opaque', 1) for n in range(4)])])
    assert same['compare'] == 12 and same['credited'] == 4
    # A correlated prefix can make the next nonce certain although the marginal is uniform.
    prefix = evaluate([(1, ['opaque'], [(n,'opaque',1)]) for n in range(4)])
    assert prefix['compare'] == 0 and F(prefix['nonce_cap'],prefix['draw_total']) == 1
    online = evaluate([(1, [], [(n,'newly signed',1) for n in range(4)])])
    assert online['outside'] == 4 and online['compare'] == 0
    honest_null = evaluate([(1, [], [(None,None,3)])])
    assert honest_null['credited'] == honest_null['outside'] == honest_null['compare'] == 0
    # Per-prefix ticket totals 2 and 3 require denominator refinement. The zero-weight
    # branch has no continuation law and requires no conditional division.
    mixed = evaluate([(1,['opaque'],[(0,'opaque',1),(1,None,1)]),
                      (2,['opaque'],[(0,'opaque',1),(2,'opaque',1),(3,'newly signed',1)]),
                      (0,[],[])])
    assert (mixed['single_total'],mixed['pair_total'],mixed['credited'],mixed['outside'],mixed['compare']) == (18,108,11,4,16)
    # Tiny exact challenge/success tables, including missing and outside-slot outcomes.
    tried = 0
    for choice in product((None,'a','b','online'), repeat=4):
        for inventory in [[], ['a'], ['a','a'], ['a','b']]:
            evaluate([(1,inventory,[(n, msg, 1) for n,msg in enumerate(choice)])])
            tried += 1
    # Strict illustrative real/ideal exclusion: two externally ruled-out online/forgery
    # branches and collision terms are genuinely assumed absent in this hypothetical law.
    exact = evaluate([(1,['opaque'],[(0,'opaque',1), (1,None,1),(2,None,1),(3,None,1)])])
    k=2
    assert exact['compare']==0 and k*k>exact['prefix_total']*exact['slots']*exact['nonce_cap']*k
    assert F(exact['outside']+k,exact['single_total']) + F(1,4) <= F(3,4)
    assert F(3,4)-F(exact['credited']+exact['outside'],exact['single_total'])>F(1,4)
    return {'same_statement':same,'conditionally_fixed_nonce':prefix,'online_issuer_allowed':online,
            'stopped_before_approval':honest_null,'mixed_denominators':mixed,'tables_exhausted':tried,
            'example_real':'3/4','example_epsilon':'1/4','example_single_ideal':'1/4',
            'deployed_real_approval_rate':None}


if __name__=='__main__':
    import json
    print(json.dumps(run(),sort_keys=True,indent=2))
