"""Separate enumeration of the measured columns, their common leaves and the addressed suffix."""
from collections import Counter
from itertools import product

import joint_header_callback_bound_vectors as tail


STARTS = ((1, ('east',), 2), (2, ('west',), 1), (3, ('east',), 1), (4, ('null',), 0))
WIDTH = 4


def columns(state, history):
    if history[-1] in ('ready', 'deny'):
        return None
    if history[-1] == 'retry':
        return (((state, 'ready'), (state, 'ready'), 2),
                ((state, 'deny'), (state, 'deny'), 1),
                ((state, 'retry'), (state, 'retry'), 1))
    return (((state, 'ready'), (state, 'ready'), 1),
            ((state, 'retry'), (state, 'retry'), 1),
            ((1, 'ready'), (3, 'ready'), 1),
            ((1, 'deny'), (2, 'retry'), 1),
            ((4, 'deny'), (4, 'ready'), 0))


def rank(rows, i, side):
    for row in rows:
        if i < row[2]:
            return row[side]
        i -= row[2]
    raise AssertionError('unnormalized prefix kernel')


def actual(side, depth, starts):
    # Each device follows its own state, observations and public stop decision.
    counts = Counter()
    for state, history, weight in starts:
        for tape in product(range(WIDTH), repeat=depth):
            s, h = state, history
            for draw in tape:
                edges = columns(s, h)
                if edges is None:
                    break
                s, observed = rank(edges, draw, side)
                h += (observed,)
            counts[s, h] += weight
    return counts


def matched(starts, depth):
    good, bad = Counter(), Counter()

    def visit(state, history, weight, remaining):
        if not weight:
            return
        edges = columns(state, history)
        if remaining == 0 or edges is None:
            good[state, history] += weight * WIDTH**remaining
            return
        assert sum(row[2] for row in edges) == WIDTH
        for left, right, w in edges:
            if left == right:
                visit(left[0], history + (left[1],), weight*w, remaining-1)
            else:
                cause = 'protected_only' if left[1] == right[1] else 'public'
                bad[cause] += weight*w * WIDTH**(remaining-1)

    for state, history, weight in starts:
        visit(state, history, weight, depth)
    return good, bad


def run(world, bit, end, raw, frames):
    state, prefix = end
    history = []
    for i, block in enumerate(raw):
        if tail.key(history) is None:
            break
        # The environment can explicitly act on its previous addressed private
        # reply and the public prefix. The host sees the resulting signal.
        if prefix[0] == 'west' and history and (tail.OWNER, b'wait') in history[-1][1]:
            break
        # Protected states 1 and 3 have the same public implementation here.
        # A second registered private address has a pending notification in state 3.
        ordinary = 1 if state == 3 else state
        event, _, _ = tail.event(world, bit, ordinary, raw[:i], block, history, frames)
        if i == 1 and state == 3:
            event = event[0], event[1] + (((2, 8), b'pending'),)
        history.append(event)
    return history


def test(prefix, history):
    if prefix[-1] != 'ready':
        return prefix[-1] == 'deny'
    return ((tail.test(history) or bool(history and ((2, 8), b'pending') in history[-1][1])) if prefix[0] == 'east' else
            (any(row[0][2] for row in history) or bool(history and (tail.OWNER, b'go') in history[-1][1])))


def check_one(frames, steps, rounds, starts, gate):
    ends = [actual(side, steps, starts) for side in (0, 1)]
    good, bad = matched(starts, steps)
    zero = sum(w for _, _, w in starts) == 0
    ok = lambda h: gate and h[-1] == 'ready'
    setup = Counter({e: w for e, w in good.items() if ok(e[1])})
    prefix_total = sum(w for _, _, w in starts) * WIDTH**steps
    assert all(sum(rows.values()) == prefix_total for rows in ends)
    assert sum(good.values()) + sum(bad.values()) == prefix_total
    assert all(not any(w and e[1][0] == 'null' for e, w in rows.items()) for rows in ends)
    block = len(tail.BLOCKS)**rounds
    stop = sum(w*block for (_, h), w in good.items() if not ok(h) and test(h, []))
    full, kept, game, caps = [0, 0], [0, 0], [0, 0], [0, 0]
    histogram_sizes, private_witness = [], []
    for bit in (0, 1):
        full_hist, covered_hist = Counter(), Counter()
        for (s, pre), w in good.items():
            if not ok(pre):
                covered_hist[pre, ()] += w*block
        for (s, pre), w in ends[bit].items():
            if not w:
                continue
            for raw in product(tail.BLOCKS, repeat=rounds):
                history = run(0, bit, (s, pre), raw, frames) if ok(pre) else []
                full_hist[pre, tuple(history)] += w
                full[bit] += w * test(pre, history)
        for (s, pre), w in setup.items():
            for raw in product(tail.BLOCKS, repeat=rounds):
                source = run(0, bit, (s, pre), raw, frames)
                driver = run(1, bit, (s, pre), raw, frames)
                covered_hist[pre, tuple(source)] += w
                kept[bit] += w * test(pre, source)
                game[bit] += w * test(pre, driver)
                # The unlisted-public-key and unrestricted callback fallback
                # of #291 count the exact first differing round of either type.
                caps[bit] += w * (tail.first(source, driver) is not None)
        assert kept[bit]+stop <= full[bit] <= kept[bit]+stop+block*sum(bad.values())
        assert all(full_hist[transcript] >= w for transcript, w in covered_hist.items())
        assert sum((full_hist-covered_hist).values()) == block*sum(bad.values())
        assert sum(full_hist.values()) == prefix_total*block
        assert sum(w*test(pre, history) for (pre, history), w in full_hist.items()) == full[bit]
        histogram_sizes.append(len(full_hist))
        public_answers = {}
        for (pre, history), w in full_hist.items():
            if w:
                public_view = pre, tuple((tail.key(history[:i])[1], row[0]) for i, row in enumerate(history))
                public_answers.setdefault(public_view, set()).add(test(pre, history))
        private_witness.append(any(len(answers) == 2 for answers in public_answers.values()))
    eps = abs(game[0]-game[1])
    charge = block*sum(bad.values()) + sum(caps)+eps
    assert abs(full[0]-full[1]) <= charge
    if rounds == 2 and steps == 2 and gate and not zero:
        assert eps > 0 and all(v > 0 for v in caps)
        assert all(bad[c] > 0 for c in ('protected_only', 'public'))
        assert stop > 0 and full[0] != full[1] and all(private_witness)
        assert any(l != r and x == y for l, x in setup for r, y in setup)
        assert 0 < charge < prefix_total*block
    if not setup:
        assert eps == sum(caps) == 0
    return dict(steps=steps, rounds=rounds, handoff_enabled=gate, mass=prefix_total*block,
                matched_handoffs=sum(setup.values()), stopped=sum(good.values())-sum(setup.values()),
                mismatch=dict(bad), prefix_only_accept=stop, actual_accept=full, matched_accept=kept,
                game_accept=game, shared_game_gap=eps, arm_bounds=caps, complete_bound=charge,
                distinct_full_transcripts=histogram_sizes, private_test_distinguishes_equal_public_views=private_witness)


def examples(lines):
    frames = {}
    for line in lines:
        size, n, left, right = line.split()
        frames[int(size), int(n)] = bytes.fromhex(left), bytes.fromhex(right)
    return [check_one(frames, *case) for case in (
        (2, 2, STARTS, True), (0, 1, STARTS, True), (2, 0, STARTS, True),
        (2, 2, STARTS, False), (2, 2, (STARTS[-1],), True))]
