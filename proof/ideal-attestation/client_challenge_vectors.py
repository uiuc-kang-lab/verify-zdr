"""Exhaustive small alphabets with independently computed complete tapes and prefix recursion."""
from fractions import Fraction
from itertools import product

def cases():
    m,q=4,3
    def evaluate(snapshot):
        def recurse(h):
            remaining=q-len(h)
            if not remaining:
                return 0
            offered=set(snapshot(h))
            return sum(m**(remaining-1) if x in offered else recurse(h+(x,)) for x in range(m))
        all_tapes=list(product(range(m),repeat=q))
        n=sum(any(s[i] in snapshot(s[:i]) for i in range(q)) for s in all_tapes)
        assert n==recurse(())
        return n
    honest=evaluate(lambda h:h)
    # Duplicate authorized issuances reuse a challenge; caller value is chosen only from the past.
    adaptive=evaluate(lambda h:[] if 3 in h else [*h, *h, (sum(h)+1)%m, (sum(h)+1)%m])
    once=evaluate(lambda h:[] if 3 in h else [*h,(sum(h)+1)%m])
    preannounced=evaluate(lambda h: [0,0,0] if len(h)==0 else [])
    assert honest==40 and adaptive==once and preannounced==16
    assert evaluate(lambda h:[])==0
    # One honest draw, a caller preannounces 0. A pure birthday term at q=1 would give zero.
    known=Fraction(sum(x==0 for x in range(m)),m)
    # One honest draw: caller obtains exactly that value after disclosure. There was no pre-draw exposure.
    late=Fraction(sum(x in [x] for x in range(m)),m)
    # Only one successful completion on each of four possible tickets. Unconditional numerator remains one.
    selective=[x for x in range(m) if x==0]
    assert known==Fraction(1,4) and late==1 and len(selective)==1
    return {'alphabet':m,'draws':q,'total':m**q,'honest_collision':honest,'adaptive_stopped':adaptive,
            'same_after_duplicate_issuance':once,'single_preannounced_value':preannounced,
            'single_draw_known':str(known),'single_draw_late_owner':str(late),
            'success_selected_all_match':{'accepted':1,'matched':1,'whole_tickets':m}}
