"""Enumerate an independent eight-block permutation model for the measured chain."""
from collections import Counter
from itertools import permutations
from math import factorial


def weight(view, start, label, masks, size):
    """Count padded (first, second) tickets without inspecting permutation completions."""
    y, z = label // size ^ masks[0], label % size ^ masks[1]
    d = size - len(view)
    used = set(view.values())
    if start in view:
        if view[start] != y:
            return 0
        if y in view:
            return d * (d - 1) if view[y] == z else 0
        return (d - 1) if z not in used else 0
    if y in used:
        return 0
    at = view | {start: y}
    if y in at:
        return (d - 1) if at[y] == z else 0
    return int(z not in used and z != y)


def replay():
    size = 8
    masks = (5, 6)
    cases = [
        ("untouched", {}, 3),
        ("both inputs known", {2: 6, 6: 7, 0: 4}, 2),
        ("first input known", {1: 3, 5: 1}, 1),
        ("second may be known", {5: 0, 1: 4}, 3),
        ("known self loop", {3: 3, 5: 7}, 3),
        ("three free entries", {1: 2, 2: 0, 4: 5, 5: 4, 6: 6}, 3),
    ]
    result = {}
    for name, view, x in cases:
        unused_x = sorted(set(range(size)).difference(view))
        unused_y = sorted(set(range(size)).difference(view.values()))
        denominator = len(unused_x) * (len(unused_x) - 1)
        count = Counter()
        for outputs in permutations(unused_y):
            table = view | dict(zip(unused_x, outputs))
            y = table[x]
            z = table[y]
            count[(y ^ masks[0]) * size + (z ^ masks[1])] += 1
        population = factorial(len(unused_x))
        widths = [weight(view, x, k, masks, size) for k in range(size * size)]
        if sum(widths) != denominator or sum(count.values()) != population:
            raise ValueError("incomplete finite sample space")
        if any(width * population != count[k] * denominator for k, width in enumerate(widths)):
            raise ValueError("lazy and full finite experiments differ for " + name)
        result[name] = dict(permutations=population, denominator=denominator, maximum_fibre=max(widths),
                            supported_keys=len(count), checked_labels=size * size)
    if result["untouched"]["maximum_fibre"] != size - 1 or result["both inputs known"]["supported_keys"] != 1:
        raise ValueError("finite experiment missed self-loop or forced collision")
    return result


def examples():
    """Evaluate the formal upper bound for one explicitly conditional AES-size example."""
    from fractions import Fraction

    b = 1 << 128
    n, f = 100, 3
    delta = Fraction((2**96 - 2**32 - 1) * (n * (f + 1) + n * (n - 1) // 2),
                     b * (b - 1) * (b - 2) * (b - 3) * (b - 4))
    outputs = {}
    for name, maximum, bits in (("self-loop label absent", f, 254), ("self-loop label present", f + b - 2, 127)):
        c = Fraction(maximum, b * (b - 1))
        if c + (1 - c) * delta >= Fraction(1, 2**bits):
            raise ValueError("invalid exact rational example " + name)
        outputs[name] = bits
    return dict(prior_cells_at_expansion_key=0, distinct_reserved_labels=f, returning_attempts=n,
                strict_bits=outputs)
