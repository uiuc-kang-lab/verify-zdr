"""Finite prefix certificate and direct stopped-observer replay for the pinned two-owner fixture."""
from collections import Counter
from fractions import Fraction

END = None


def require(condition, message):
    if not condition:
        raise ValueError(message)


def bucket(rows, prefix):
    cells = Counter()
    for word, tickets in rows:
        require(type(tickets) is int and tickets >= 0, "invalid ticket multiplicity")
        if word[:len(prefix)] == prefix:
            token = word[len(prefix)] if len(word) > len(prefix) else END
            cells[token] += tickets
    return +cells


def stopped(word, rule):
    prefix = ()
    while not rule(prefix) and not (prefix and prefix[-1][-1]) and len(prefix) < len(word):
        prefix = word[:len(prefix) + 1]
    return prefix, rule(prefix), bool(prefix and prefix[-1][-1])


def fit(left, right, m, reserve):
    require(0 < m <= min(left.total(), right.total()), "unavailable live mass")
    require(sum(reserve.values()) <= m, "double-reserved tickets")
    for key, q in reserve.items():
        require(type(q) is int and q >= 0, "invalid reservation")
        require(q * left.total() <= m * left[key], "overdraws left conditional law")
        require(q * right.total() <= m * right[key], "overdraws right conditional law")


def complete_next(left, right, m, reserve):
    # Explicit joint next-event law, independent of unrevealed suffixes.
    fit(left, right, m, reserve)
    a = {k: m * Fraction(left[k], left.total()) for k in left.keys() | right.keys()}
    b = {k: m * Fraction(right[k], right.total()) for k in a}
    z = m - sum(reserve.values())
    table = {(i, j): (reserve.get(i, 0) if i == j else 0)
             + ((a[i] - reserve.get(i, 0)) * (b[j] - reserve.get(j, 0)) / z if z else 0)
             for i in a for j in b}
    for i in a:
        require(sum(table[i, j] for j in b) == a[i], "left marginal changed")
        require(sum(table[j, i] for j in a) == b[i], "right marginal changed")


def certificate(left, right, rule, depth):
    total = sum(t for _, t in left)
    require(total == sum(t for _, t in right), "different trial units")
    kept, paid = Counter(), Counter()

    def step(prefix, m, n):
        if m == 0:
            return
        if rule(prefix) or (prefix and prefix[-1][-1]):
            kept[stopped(prefix, rule)] += m
            return
        if n == 0:
            paid["unresolved_depth"] += m
            return
        l, r = bucket(left, prefix), bucket(right, prefix)
        reserve = {k: min(m * l[k] // l.total(), m * r[k] // r.total()) for k in l.keys() | r.keys()}
        complete_next(l, r, m, reserve)
        paid["local_residual"] += m - sum(reserve.values())
        for token, q in reserve.items():
            if token is END:
                kept[stopped(prefix, rule)] += q
            else:
                step(prefix + (token,), q, n - 1)

    step((), total, depth)
    require(kept.total() + paid.total() == total, "charged a ticket twice")
    for rows in (left, right):
        actual = Counter()
        for word, tickets in rows:
            actual[stopped(word, rule)] += tickets
        require(kept <= actual, "unsupported stopped vote")
    return paid.total()


def examples(ready):
    vectors = ready["host_vectors"]
    lanes = vectors["archived_release_lanes"]
    replies = vectors["archived_reply_lanes"]
    blocked = vectors["contrasts"]["blocked_reply_lanes"]
    require((lanes, replies, blocked) == ([1, 0], [0, 1], [1, 0]), "wrong source branches")
    for name in ("max", "cortex-a53"):
        row = vectors["profiles"][name]
        require(row["release_lanes"] == lanes and row["service_lanes_in_model"] == lanes
                and row["reply_lanes"] == replies, "different scheduler or public readout")
        wires = dict(zip(row["reply_lanes"], row["wires"], strict=True))
        releases = tuple(("first-complete", lane, "", False) for lane in lanes)

        def word(order):
            return releases + tuple(("second-read", lane, wires[lane], False) for lane in order)

        slow, fast, end = word(blocked), word(replies), releases
        l0, r0 = [(fast, 11), (slow, 9), (end, 4)], [(fast, 8), (slow, 12), (end, 4)]
        # Different post-stop behavior occupies real rows. The observer never receives it.
        changed_tail = fast[:3] + (("later", 1, "", False),)
        left, right = [(changed_tail, 13), (slow, 8), (end, 3)], [(fast, 6), (slow, 13), (end, 5)]
        rule = lambda h: bool(h and h[-1][0] == "second-read")
        yes = lambda h: rule(h) and h[-1][1] == 0

        def votes(rows):
            return sum(m for w, m in rows if yes(stopped(w, rule)[0]))

        scores = list(map(votes, (left, l0, r0, right)))
        charge = [certificate(left, l0, rule, 5), abs(votes(l0) - votes(r0)), certificate(right, r0, rule, 5)]
        require(scores == [13, 11, 8, 6] and charge == [2, 3, 2] and
                abs(scores[0] - scores[3]) == sum(charge), "wrong projected application accounting")
        require(certificate(left, l0, lambda _: True, 0) == 0, "charged initial stop")
        require(certificate(left, l0, lambda _: False, 0) == 24, "erased unexamined horizon")
        require(not stopped(end, rule)[2], "invented terminal marker")

    terminal = ("explicit-terminal", 0, "", True)
    require(certificate([((terminal, terminal), 3)], [((terminal,), 3)], lambda _: False, 1) == 0,
            "charged after an explicit terminal item")
    require(certificate([((), 2)], [((terminal,), 2)], lambda _: False, 1) == 2,
            "exhaustion hid a terminal item")
    # Four survivors at an unequal-mass prefix; reserve all four only using hindsight.
    l, r = Counter(a=4), Counter(a=4, b=4)
    try:
        fit(l, r, 4, {"a": 4})
    except ValueError as err:
        require(str(err) == "overdraws right conditional law", str(err))
    else:
        raise ValueError("accepted survivor-biased conditional law")
    complete_next(l, r, 4, {"a": 2})
    return {"profiles": ["max", "cortex-a53"], "release_lanes": lanes, "ready_reply_lanes": replies,
            "blocked_reply_lanes": blocked, "illustrative_weight": 24, "votes": scores, "charges": charge,
            "actual_gap": 7, "post_stop_suffixes_may_differ": True, "exhaustion_is_terminal": False,
            "survivors_at_unequal_prefix": 4, "eligible_child_survivors": 2}
