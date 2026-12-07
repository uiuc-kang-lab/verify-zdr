"""Enumerate a small complete experiment with one adaptive public scheduler."""

from itertools import product


def prefix(key, plan, tickets, measured):
    history = []
    marked = False
    for ticket in tickets:
        if not history:
            # Mismatch only in the private successor on one first ticket.
            marked = measured and ticket == 0
            history.append(("ready", ticket))
        elif plan and history[0] == ("ready", 0):
            history.append(("reply", key ^ ticket))
        else:
            break
    return tuple(history), marked


def examples():
    counts = dict.fromkeys(
        (
            "mass",
            "first_difference",
            "real",
            "middle",
            "dummy",
            "game_left",
            "game_right",
            "left_mismatch",
            "right_mismatch",
        ),
        0,
    )
    for key, plan, first, second, coin in product(
        range(2), range(2), range(2), range(2), range(4)
    ):
        trace, held = prefix(key, plan, (first, second), True)
        other, ideal_held = prefix(key, plan, (first, second), False)
        if trace != other or ideal_held:
            raise ValueError("unexpected protected-state example")

        # Side information and all prefix observations remain in the view.
        def view(bit, trace=trace):
            return trace, (bit,), ("complete", len(trace))

        real = view(held or coin < 3)
        middle, dummy = view(coin < 3), view(coin < 1)
        game_left = view(coin < 3 and not (coin == 2 and key))
        game_right = view(coin < 1 or (coin == 1 and key))
        for name, full in (
            ("real", real),
            ("middle", middle),
            ("dummy", dummy),
            ("game_left", game_left),
            ("game_right", game_right),
        ):
            counts[name] += int(full[1][0])
        counts["first_difference"] += held != ideal_held
        counts["left_mismatch"] += middle != game_left
        counts["right_mismatch"] += dummy != game_right
        counts["mass"] += 1
    expected = {
        "mass": 64,
        "first_difference": 32,
        "real": 56,
        "middle": 48,
        "dummy": 16,
        "game_left": 40,
        "game_right": 24,
        "left_mismatch": 8,
        "right_mismatch": 8,
    }
    if counts != expected:
        raise ValueError(f"incorrect branch, retention or weighting: {counts}")
    eps = abs(counts["game_left"] - counts["game_right"])
    if abs(counts["real"] - counts["dummy"]) > (
        counts["first_difference"]
        + counts["left_mismatch"]
        + eps
        + counts["right_mismatch"]
    ):
        raise ValueError("global finite bound failed")
    # The public bit is K in one arm and !K in the other: the complete
    # unconditional laws agree, whereas fixing K yields disjoint observations.
    keyed = {key: (int(key), int(not key)) for key in (False, True)}
    unconditional = tuple(
        sum(counts[arm] for counts in keyed.values()) for arm in (0, 1)
    )
    if unconditional != (1, 1) or any(abs(a - b) != 1 for a, b in keyed.values()):
        raise ValueError("conditioning counterexample failed")
    return counts | {"example_game_gap": eps}
