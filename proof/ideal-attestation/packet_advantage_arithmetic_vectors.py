"""Small exhaustive signed game and exact rational polynomial cross-checks."""
from fractions import Fraction
from math import prod


def vectors():
    pol = (
        (2, ((0, 1), (1, 2)), 0),
        (8, ((0, 1),), 1),
        (3, (), 2),
        (2, ((0, 1),), 3),
    )
    def real(count, leaves):
        return sum((c * prod(count[i]**p for i,p in power) * leaves[leaf]
                    for c,power,leaf in pol), Fraction())
    def normal(count, leaves):
        d = prod(q.denominator for q in leaves)
        n = [q.numerator * (d//q.denominator) for q in leaves]
        total = sum(c * prod(count[i]**p for i,p in power) * n[leaf] for c,power,leaf in pol)
        assert Fraction(total, d) == real(count, leaves)
        return total, d
    cap = [Fraction(1, 600), Fraction(2, 517), Fraction(1, 219), Fraction(1, 1024)]
    c = normal([3, 2], cap)
    bounds = [Fraction(0), Fraction(1, 17), Fraction(1, 3), Fraction(1), Fraction(7, 4)]
    checked = orientations = 0
    for w in range(1, 14):
        for a in range(w+1):
            for b in range(w+1):
                success, wrong = w-a+b, w-b+a
                assert success + wrong == 2*w
                signed = Fraction(success-wrong, 2*w)
                assert signed == Fraction(b-a, w)
                for fwd in bounds:
                    for rev in bounds:
                        checked += 1
                        if signed > fwd or -signed > rev:
                            continue
                        orientations += 1
                        bound = max(fwd, rev)
                        eps = min(w,(w*bound.numerator)//bound.denominator)
                        assert success <= wrong + 2*eps and wrong <= success + 2*eps
                        assert eps == w or (eps + 1)*bound.denominator > w*bound.numerator
                        assert eps*bound.denominator <= w*bound.numerator
    monotone = 0
    for x in range(4):
        for y in range(3):
            for i in range(1, 8):
                value = normal([x,y], [q / i for q in cap])
                assert Fraction(*value) <= Fraction(*c)
                monotone += 1
    assert real([0,0],cap) == 3*cap[2]
    assert Fraction(*c)-real([3,2],cap[:-1]+[Fraction(0)]) == Fraction(6,1024)
    return {"signed_assignments":checked,"applicable_pairs_of_signed_bounds":orientations,
            "monotone_rational_polynomials":monotone,"cap_fraction":str(Fraction(*c)),
            "reciprocal_contribution":"6/1024","subunit_floor":(11*2)//5,
            "saturated_at_mass":min(11,(11*7)//4),"equal_counts_and_zero_bound":0}
