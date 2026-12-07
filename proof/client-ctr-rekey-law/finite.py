"""Check finite analogues, including uniform full tables and a real reused label."""
from collections import Counter
from itertools import permutations, product
from math import factorial


def replay():
    block_count = 8
    table_counts = Counter(p[:6] for p in permutations(range(block_count)))
    residual_count = factorial(block_count - 6)
    if set(table_counts.values()) != {residual_count}:
        raise ValueError("six-output exposures have unequal completion counts")
    triples = list(permutations(range(block_count), 3))
    pairs = {z: list(permutations(sorted(set(range(block_count)) - set(z)), 2)) for z in triples}
    remaining = block_count - 5
    for z in triples:
        for pair in pairs[z]:
            counts = [table_counts[z + pair + (r,)] for r in range(block_count) if r not in z + pair]
            if counts != [residual_count] * remaining:
                raise ValueError("conditional rekey or final counter frequencies differ")
    # Select a continuation using the returned first three blocks. Every
    # admitted row obeys the bound even after that decision.
    used = {(7, 6), (4, 6), (1, 6)}
    continued = [z for z in triples if z[0] + z[1] > z[2]]
    if not any(sum(pair in used for pair in pairs[z]) == len(used) for z in continued):
        raise ValueError("missing attained conditional example")
    if any(sum(pair in used for pair in pairs[z]) > len(used) for z in continued):
        raise ValueError("continued draw exceeds the forbidden-label count")
    zs = ((0, 1, 2), (7, 6, 5), (2, 3, 4))
    pair_count = len(pairs[zs[0]])
    hits = 0
    for word in product(*(pairs[z] for z in zs)):
        seen = set(used)
        for new in word:
            if new in seen:
                hits += 1
                break
            seen.add(new)
    if hits * pair_count > pair_count**len(zs) * (3 * len(used) + 3):
        raise ValueError("three-step stopped-history bound fails")
    # A full table indexed by *physical counter* is held fixed. The first
    # returned key equals the selected active key and a different V follows.
    table = (6, 3, 1, 7, 2, 0, 4, 5)
    v = 0
    first = tuple(table[(v + i) % block_count] for i in range(1, 7))
    key = first[3:5]
    db = {key: table}
    second = tuple(db[key][(first[5] + i) % block_count] for i in range(1, 7))
    if first != (3, 1, 7, 2, 0, 4) or second != (0, 4, 5, 6, 3, 1):
        raise ValueError("key reuse did not honor the installed full table")
    return {
        "alphabet": block_count, "enumerated_full_permutations": factorial(block_count),
        "six_block_exposures": len(table_counts), "completions_per_exposure": residual_count,
        "conditioned_output_rows": len(continued), "pair_choices_per_row": pair_count,
        "three_step_tapes": pair_count**3, "three_step_first_collisions": hits,
        "stored_table_reuse_outputs": [first, second],
    }
