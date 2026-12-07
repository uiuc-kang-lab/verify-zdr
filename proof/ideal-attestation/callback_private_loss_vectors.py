"""Finite fair experiment with independently evaluated complete and stopped-prefix counts."""
from collections import Counter
from itertools import product

ADDRESS = (3, 4)
FOREIGN = ((7, 8), "closed")
ACK = ((2, 0), "connected")
WITHHELD = None
EMPTY = b""
LABELS = ("left_withheld", "right_withheld", "collision", "different_qualified", "other_private")


def delivered(address, record):
    return [] if record is WITHHELD else [(address, ("record", record))]


def row(previous, block):
    variant = (block + 3 * sum(previous)) % 16
    left, right = b"answer", b"answer"
    la, ra = ADDRESS, ADDRESS
    lp, rp = [ACK], [ACK]
    ls, rs = [FOREIGN], [FOREIGN]
    checkpoint = (b"weights-1", b"weights-1")
    aligned, selected = True, True
    if variant == 0:
        left = right = WITHHELD
    elif variant in (1, 4, 15):
        left = WITHHELD
    elif variant == 2:
        right = WITHHELD
    elif variant == 5:
        checkpoint, right = (b"weights-1", b"weights-3"), b"other answer"
    elif variant == 6:
        aligned, right = False, b"cancelled"
    elif variant == 7:
        rs = []
    elif variant == 8:
        selected, rp = False, []
    elif variant == 9:
        # The opposite frame already contains the reply. Both full private lists match.
        left, lp = WITHHELD, lp + delivered(ADDRESS, right)
    elif variant == 10:
        aligned = False
    elif variant == 11:
        aligned, ra = False, (3, 5)
    elif variant == 13:
        left = right = EMPTY
    x = (variant, lp + delivered(la, left) + ls)
    y = (17 if variant in (4, 14) else variant, rp + delivered(ra, right) + rs)
    if x[0] != y[0]:
        label = "public"
    elif not selected or (lp, ls) != (rp, rs):
        label = "other_private" if x[1] != y[1] else None
    elif delivered(la, left) == delivered(ra, right):
        label = None
    elif left is WITHHELD:
        label = "left_withheld"
    elif right is WITHHELD:
        label = "right_withheld"
    elif aligned:
        def toy_hash(value):
            return sum(value) % 2
        assert checkpoint[0] != checkpoint[1] and toy_hash(checkpoint[0]) == toy_hash(checkpoint[1])
        label = "collision"
    else:
        label = "different_qualified"
    return x, y, label


def vectors(depth=3):
    direct = Counter()
    for tape in product(range(16), repeat=depth):
        left, right = [], []
        for i, block in enumerate(tape):
            if left and left[-1][0] == 12:
                break
            x, y, _ = row(tape[:i], block)
            left.append(x)
            right.append(y)
            if x[0] != y[0]:
                direct["public"] += 1
                break
            if x[1] != y[1]:
                direct["private"] += 1
                break
        else:
            assert left == right
    active = [()]
    costs = Counter()
    for _ in range(depth):
        for k in list(costs):
            costs[k] *= 16
        future = []
        for prefix in active:
            for block in range(16):
                x, _, label = row(prefix, block)
                if label is not None:
                    costs[label] += 1
                elif x[0] != 12:
                    future.append((*prefix, block))
        active = future
    private = sum(costs[k] for k in LABELS)
    assert direct == Counter(public=costs["public"], private=private)
    assert all(costs[k] > 0 for k in LABELS) if depth else not costs
    assert row((), 9)[0] == row((), 9)[1] and row((), 9)[2] is None
    assert delivered(ADDRESS, None) != delivered(ADDRESS, EMPTY)
    return {"width": 4, "rounds": depth, "full_tapes": 16**depth,
            "first_private": private, "first_public": costs["public"],
            "matched_or_stopped": 16**depth - private - costs["public"],
            "private_classes": {k: costs[k] for k in LABELS}}


def common_inputs(depth=3):
    def flags(prefix, command):
        code = (command + 3 * sum(prefix)) % 16
        return code in (4, 14), code in (0, 1, 4, 9, 15), code in (0, 2, 9), code == 12

    private = 0
    for tape in product(range(16), repeat=depth):
        for i, block in enumerate(tape):
            public_diff, lm, rm, stop = flags(tape[:i], block)
            body = b"same model output"
            left = [ACK] + delivered(ADDRESS, None if lm else body) + [FOREIGN]
            right = [ACK] + delivered(ADDRESS, None if rm else body) + [FOREIGN]
            if public_diff:
                break
            if left != right:
                private += 1
                break
            if stop:
                break
    active, mass = [()], 0
    for _ in range(depth):
        future = []
        mass *= 16
        for prefix in active:
            for block in range(16):
                pub, lm, rm, stop = flags(prefix, block)
                if not pub and lm != rm:
                    mass += 1
                elif not pub and not stop:
                    future.append((*prefix, block))
        active = future
    assert private == mass
    return {"rounds":depth,"width":4,"full_tapes":16**depth,"direct_private":private,"timing_only_numerator":mass}
