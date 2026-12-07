"""Independent integer enumeration of the private test and conditioned accounting."""
from fractions import Fraction


def examples():
    weights = [1, 3, 0]
    n, lengths = 5, 8192
    result = dict(mass=0, reached=0, headers=0, bank_headers=0, residual=0, both=0)
    for history, w in enumerate(weights):
        for index in range(n):
            reached = index < (3 if history == 0 else 2)
            bank = index == (0 if history == 0 else 4)
            for bits in range(lengths):
                expected = (256+bits).to_bytes(4, 'big')[:3]
                guessed = bytes((0, 0, 1 + index))
                header = reached and expected == guessed
                receipt = (bank and bits % 2 == 0) or (not bank and bits % 17 == 0)
                for field, value in [('mass', True), ('reached', reached), ('headers', header),
                                     ('bank_headers', bank and header), ('both', header and receipt),
                                     ('residual', not bank and header and receipt)]:
                    result[field] += w * value
    assert result['both'] <= min(result['headers'], result['bank_headers']+result['residual'])
    assert result['headers'] == (3+3*2)*256
    assert result['reached'] == 9*lengths and result['mass'] == 20*lengths
    # Same marginals on two equiprobable trials, with opposite dependence.
    a = (True, False)
    marginals = [sum(a), sum(a)]
    intersections = [sum(i and j for i,j in zip(a, b)) for b in (a, a[::-1])]
    assert marginals == [1, 1] and intersections == [1, 0]
    # Different real and ideal prefixes and denominators; no matched marginal.
    real = Fraction(2, 7)
    ideal = Fraction(result['both'], result['mass'])
    upper = Fraction(result['residual']+result['bank_headers'],result['mass'])
    assert real-ideal >= real-upper
    return {'illustrative_five_scalar_population':result, 'real_rate':str(real),
            'ideal_rate':str(ideal),'signed_gap_lower':str(real-upper),
            'two_equal_marginals_possible_intersections':intersections}
