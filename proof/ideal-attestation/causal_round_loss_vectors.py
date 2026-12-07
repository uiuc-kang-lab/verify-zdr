"""Finite adaptive schedules for the conditional first-discrepancy recurrence."""
from itertools import product


def bits(values, width):
    return tuple((value >> shift) & 1 for value in values for shift in reversed(range(width)))


def masked_blocks(values, width, seed):
    past = ()
    transformed = []
    number = 0
    for i, bit in enumerate(bits(values, width)):
        flip = bool(past) and ((sum(past) + seed + len(past)) % 4 == 1)
        number = (number << 1) | (bit ^ flip)
        past += (bit,)
        if (i + 1) % width == 0:
            transformed.append(number)
            number = 0
    return transformed if width else [0 for _ in values]


def env(history):
    if not history:
        return 0
    _, _, previous = history[-1]
    owner, record = previous
    if owner == 0 and record == 0:
        return None
    return (owner + record) % 3


def run(tape, seed, simulated):
    history = []
    for ordinal, coin in enumerate(tape):
        command = env(history)
        if command is None:
            break
        owner = (command + seed) % 2
        wire = (coin + command) % 4
        record = (coin + command + seed) % 3
        if simulated:
            if ordinal == 1 and coin == 3:
                wire = (wire + 1) % 4
                owner ^= 1
            if ordinal == 2 and coin == 0:
                owner ^= 1
        history.append((command, wire, (owner, record)))
    return history


def classify(prefix, width, seed):
    left = run(masked_blocks(prefix, width, seed), seed, False)
    right = run(prefix, seed, True)
    for first, other in zip(left, right):
        if first[1] != other[1]:
            return "public", False
        if first[2] != other[2]:
            return "private", False
    if left != right:
        raise ValueError("different stops before any observable difference")
    return None, env(left) is not None


def check(width, horizon):
    alphabet = range(2**width)
    kinds = ("public", "private")
    direct = dict.fromkeys(kinds, 0)
    local = dict.fromkeys(kinds, 0)
    stops = before_failure = 0
    mass = 0
    for seed, weight in ((0, 3), (1, 1), (2, 0)):
        if not weight:
            continue
        for full in product(alphabet, repeat=horizon):
            reason, _ = classify(full, width, seed)
            if reason:
                direct[reason] += weight
            mass += weight
        accumulated = dict.fromkeys(kinds, 0)
        for j in range(horizon):
            incurred = dict.fromkeys(kinds, 0)
            for prefix in product(alphabet, repeat=j):
                old, live = classify(prefix, width, seed)
                if live:
                    assert old is None
                    for block in alphabet:
                        reason, _ = classify(prefix + (block,), width, seed)
                        if reason:
                            incurred[reason] += 1
                elif old:
                    before_failure += weight
                else:
                    stops += weight
            for kind in kinds:
                accumulated[kind] = (2**width)*accumulated[kind] + incurred[kind]
        for kind in kinds:
            local[kind] += weight*accumulated[kind]
    if mass != 4 * (2**(horizon*width)) or local != direct:
        raise ValueError("conditional and independent full-trace counts differ")
    return {"weight": mass, "first_public": direct["public"], "first_private": direct["private"],
            "stopped_prefixes": stops, "previously_different_prefixes": before_failure}


def vectors():
    result = {f"{w}_bits_{k}_rounds": check(w, k) for w, k in ((2,3),(0,3),(2,0))}
    main = result["2_bits_3_rounds"]
    if not all(main.values()) or main["first_public"] + main["first_private"] >= main["weight"]:
        raise ValueError("adaptive witness lost a required branch")
    return result


if __name__ == "__main__":
    import json
    print(json.dumps(vectors(), indent=2, sort_keys=True))
