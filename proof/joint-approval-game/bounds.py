"""Exact integer approval bound for the single paired signing-game population."""
from fractions import Fraction
from itertools import product
from math import isqrt


def certificate(prefix_units, draws, slots, nonce_cap, loss):
    """Return the smallest certified vote cap and the attaining margin index.

    The paired denominator is prefix_units * draws**2. Inputs are integers.
    The returned cap is an upper bound on votes out of prefix_units * draws.
    """
    if any(type(n) is not int for n in (prefix_units, draws, slots, nonce_cap, loss)):
        raise ValueError('ticket counts must be integers')
    if prefix_units <= 0 or draws <= 0 or min(slots, nonce_cap, loss) < 0:
        raise ValueError('invalid population or allowance')
    if nonce_cap > draws or loss > prefix_units * draws**2:
        raise ValueError('allowance exceeds its denominator')
    imax = loss // draws
    b = prefix_units * slots
    a = b * nonce_cap

    def witness(j):
        t = j + 1
        i = max(0, min(imax, (2*t - a - b*draws + 1)//2))
        margin = (t-i)**2 - a*(t-i) - b*(loss-draws*i)
        return i, margin

    lo = imax
    hi = imax + (a + isqrt(a*a + 4*b*loss)) // 2
    while lo < hi:
        mid = (lo + hi) // 2
        if witness(mid)[1] > 0:
            hi = mid
        else:
            lo = mid + 1
    i, margin = witness(lo)
    if margin <= 0 or not (lo >= imax and (i == 0 or 2*i-2*(lo+1)+a+b*draws <= 1)
                             and (i == imax or 2*i-2*(lo+1)+a+b*draws >= -1)):
        raise ValueError('uncertified margin')
    return {'votes': lo, 'imax': imax, 'i': i, 'margin': margin,
            'approval_upper': str(min(Fraction(1), Fraction(lo, prefix_units * draws)))}


def examples():
    checked = 0
    for w, d, m in product(range(1,4), range(1,7), range(5)):
        for c in range(d+1):
            for loss in range(w*d*d+1):
                populations = []
                for u in range(loss//d+1):
                    a = w*m*c
                    g = (a+isqrt(a*a+4*w*m*(loss-u*d)))//2
                    populations.append(u+g)
                actual = certificate(w,d,m,c,loss)
                assert actual['votes'] == max(populations)
                checked += 1
    rows = [(False, None, 0), (True, None, 0), (True, 1, 0),
            (True, 1, 1), (True, 2, 1), (False, None, 1)]
    tables = 0
    for hist in product(rows,repeat=4):
        outside = sum(yes and slot is None for yes,slot,n in hist)
        alarms = sum(x[1] is not None and x[1]==y[1] and x[2]!=y[2] for x,y in product(hist,repeat=2))
        union = sum((x[0] and x[1] is None) or (x[1] is not None and x[1]==y[1] and x[2]!=y[2])
                    for x,y in product(hist,repeat=2))
        assert union==4*outside+alarms
        cap = max(sum(j is not None and n==i for _,j,n in hist) for i in (0,1))
        assert sum(yes for yes,_,_ in hist)<=certificate(1,4,2,cap,union)['votes']
        tables += 1
    qs = certificate(1,100,4,1,300)
    independent_double_credit = (4+isqrt(16+16*300))//2+3
    return {'exhaustive_integer_certificates':checked,'exhaustive_four_outcome_tables':tables,
            'hypothetical_joint':qs,'independently_reusing_same_allowance_votes':independent_double_credit,
            'hypothetical_real_floor':'1/2','hypothetical_gap':str(Fraction(1,2)-Fraction(qs['votes'],100)),
            'uniform_zero_loss_eight_slots':certificate(1,2**256,8,1,0)}
