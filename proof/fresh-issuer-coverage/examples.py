"""Integer ticket calculator for the scoped public approval-bit theorem."""
from fractions import Fraction
from itertools import product


def minimum(real_total, real_accept, ideal_total, epsilon, archive, exceptions_off_archive):
    """Return the least integral nonnegative number of newly covered ideal tickets."""
    if not isinstance(epsilon, Fraction) or epsilon < 0:
        raise ValueError("epsilon must be a nonnegative Fraction")
    if min(real_total, ideal_total) < 1 or not 0 <= real_accept <= real_total:
        raise ValueError("invalid trial weights")
    if min(archive, exceptions_off_archive) < 0:
        raise ValueError("charges must be nonnegative")
    target = ideal_total * (Fraction(real_accept, real_total) - epsilon)
    missing = target - archive - exceptions_off_archive
    return max(0, -(-missing.numerator // missing.denominator))


def checks():
    # The flags label hypothetical categories already established by the source
    # predicates. No signed offer or claimed platform observation is generated.
    illustrative = [
        ("historical and bound online", 2, True, True, False, True),
        ("exception and bound online", 1, True, False, True, True),
        ("fresh measured signer bound", 9, True, False, False, True),
        ("attempt returned missing", 2, False, False, False, False),
        ("unrelated returned document", 3, False, False, False, False),
    ]
    bins = {"archive": 0, "exception_off_archive": 0, "fresh_exclusive": 0, "rejected": 0}
    for label, weight, accepted, archive, exception, bound in illustrative:
        if not accepted:
            key = "rejected"
        elif archive:
            key = "archive"
        elif exception:
            key = "exception_off_archive"
        elif bound:
            key = "fresh_exclusive"
        else:
            raise AssertionError(label)
        bins[key] += weight
    assert bins == dict(archive=2, exception_off_archive=1, fresh_exclusive=9, rejected=5)
    assert minimum(5, 4, 17, Fraction(1, 10), 2, 1) == 9
    assert minimum(5, 2, 6, Fraction(1, 3), 1, 0) == 0

    tested = 0
    for r, i, den in product(range(1, 6), range(1, 7), range(1, 5)):
        for a, num, h, e in product(range(r + 1), range(den + 1), range(i + 1), range(3)):
            want = next(k for k in range(i + 1)
                        if Fraction(a, r) - Fraction(h + e + k, i) <= Fraction(num, den))
            assert minimum(r, a, i, Fraction(num, den), h, e) == want
            tested += 1
    return {"status": "hypothetical integer examples", "exhaustive_fraction_cases": tested,
            "positive": {"real": [4, 5], "ideal_total": 17, "epsilon": [1, 10], **bins},
            "zero": {"real": [2, 5], "ideal_total": 6, "epsilon": [1, 3],
                     "archive": 1, "exception_off_archive": 0, "required": 0},
            "overlaps": {row[0]: row[1] for row in illustrative}}


if __name__ == "__main__":
    import json
    print(json.dumps(checks(), indent=2))
