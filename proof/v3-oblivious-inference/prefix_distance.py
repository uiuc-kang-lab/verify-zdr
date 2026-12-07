"""Compute prefix charges for exact finite laws or sharp advantage bounds from history intervals."""
import argparse
from bisect import bisect_right
from collections import Counter, defaultdict
from dataclasses import dataclass, field
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path


def history_key(rounds):
    if not isinstance(rounds, list):
        raise ValueError("expected a round list")
    history = []
    for event in rounds:
        if not isinstance(event, dict) or set(event) != {"signal", "public", "private"}:
            raise ValueError("each round must contain signal, public and private")
        history.append(tuple(json.dumps(event[k], sort_keys=True, separators=(",", ":"), allow_nan=False)
                             for k in ("signal", "public", "private")))
    return tuple(history)


def law(rows):
    counts = defaultdict(int)
    if not isinstance(rows, list):
        raise ValueError("each law must be a list")
    for row in rows:
        if not isinstance(row, dict) or set(row) != {"mass", "rounds"}:
            raise ValueError("expected mass and rounds")
        mass, rounds = row["mass"], row["rounds"]
        if type(mass) is not int or mass < 0 or not isinstance(rounds, list):
            raise ValueError("expected nonnegative integer mass and a round list")
        history = history_key(rounds)
        if mass:
            counts[history] += mass
    if not counts:
        raise ValueError("both laws need positive total mass")
    return counts


def edges(counts, index, private):
    out = defaultdict(lambda: defaultdict(int))
    for history, mass in counts.items():
        past = history[:index]
        event = history[index] if index < len(history) else None
        header = event[:2] if event is not None else None
        if private:
            out[past, header][event[2] if event is not None else None] += mass
        else:
            out[past][header] += mass
    return out


def loss(left, right, nl, nr):
    """A parent absent in one arm has already lost all of its common mass."""
    common_before = common_after = 0
    max_conditional_tv = Fraction(0)
    for prefix in left.keys() & right.keys():
        a, b = left[prefix], right[prefix]
        l, r = sum(a.values()), sum(b.values())
        common_before += min(l*nr, r*nl)
        shared = a.keys() & b.keys()
        common_after += sum(min(a[key]*nr, b[key]*nl) for key in shared)
        matched = sum(min(a[key]*r, b[key]*l) for key in shared)
        max_conditional_tv = max(max_conditional_tv, 1-Fraction(matched, l*r))
    return Fraction(common_before-common_after, nl*nr), max_conditional_tv


def calculate(left_rows, right_rows):
    left, right = law(left_rows), law(right_rows)
    nl, nr = sum(left.values()), sum(right.values())
    depth = max(max(map(len, left)), max(map(len, right)))
    charges = []
    public = private = Fraction(0)
    retained = Fraction(1)
    for i in range(depth):
        pub, pub_tv = loss(edges(left, i, False), edges(right, i, False), nl, nr)
        priv, priv_tv = loss(edges(left, i, True), edges(right, i, True), nl, nr)
        public += pub
        private += priv
        retained *= (1-pub_tv)*(1-priv_tv)
        charges.append(dict(round=i+1, public_increment=str(pub), private_increment=str(priv),
                            max_public_conditional_tv=str(pub_tv), max_private_conditional_tv=str(priv_tv)))
    matched = sum(min(left[h]*nr, right[h]*nl) for h in left.keys() & right.keys())
    distance = 1-Fraction(matched, nl*nr)
    if public+private != distance or retained > 1-distance:
        raise ArithmeticError("prefix and complete-history overlap disagree")
    return dict(left_mass=nl, right_mass=nr, rounds=charges, public_total=str(public),
                private_total=str(private), exact_advantage=str(distance),
                conditional_product_upper_bound=str(1-retained))


def probability_interval(bounds):
    if not isinstance(bounds, list) or len(bounds) != 2 or any(type(v) not in (int, str) for v in bounds):
        raise ValueError("expected two exact probability bounds")
    lower, upper = map(Fraction, bounds)
    if not 0 <= lower <= upper <= 1:
        raise ValueError("invalid probability interval")
    return lower, upper


def extreme_law(bounds, priority):
    mass = [lower for lower, _ in bounds]
    remaining = 1 - sum(mass)
    for i in priority:
        added = min(remaining, bounds[i][1] - mass[i])
        mass[i] += added
        remaining -= added
    if remaining:
        raise ArithmeticError("intervals did not admit unit mass")
    return mass


def interval_advantage(data):
    open_support = isinstance(data, dict)
    if open_support:
        if set(data) not in ({"histories"}, {"histories", "unlisted"}):
            raise ValueError("expected named histories and optional unlisted bounds")
        rows = data["histories"]
        unlisted = data.get("unlisted", {"left": [0, 1], "right": [0, 1]})
        if not isinstance(unlisted, dict) or set(unlisted) != {"left", "right"}:
            raise ValueError("expected unlisted probability bounds for both laws")
    else:
        rows = data
    if not isinstance(rows, list) or (not rows and not open_support):
        raise ValueError("expected a list of histories")
    seen = set()
    left, right = [], []
    for row in rows:
        if not isinstance(row, dict) or set(row) != {"rounds", "left", "right"}:
            raise ValueError("expected rounds and both probability intervals")
        key = history_key(row["rounds"])
        if key in seen:
            raise ValueError("each complete history needs exactly one interval pair")
        seen.add(key)
        left.append(probability_interval(row["left"]))
        right.append(probability_interval(row["right"]))

    if open_support:
        left.extend((probability_interval(unlisted["left"]), (0, 0)))
        right.extend(((0, 0), probability_interval(unlisted["right"])))

    for bounds in (left, right):
        if not sum(lo for lo, _ in bounds) <= 1 <= sum(hi for _, hi in bounds):
            raise ValueError("intervals do not admit a normalized law")

    ids = range(len(left))
    # Either bound can certify an early exit once a final test attains it.
    ceiling = min(1 - sum(min(a[0], b[0]) for a, b in zip(left, right)),
                  sum(max(a[1], b[1]) for a, b in zip(left, right)) - 1)
    # Filling unlisted mass first often attains the ceiling immediately.
    seed_left = extreme_law(left, reversed(ids))
    seed_right = extreme_law(right, reversed(ids))
    chosen = tuple(i for i in ids if seed_left[i] > seed_right[i])
    best = sum((seed_left[i] - seed_right[i] for i in chosen), Fraction(0))
    left_lower = sum(lo for lo, _ in left)
    right_upper = sum(hi for _, hi in right)
    # On disjoint tails the maximizing test can accept all real residual
    # outcomes and reject all ideal residual outcomes. Only named rows vary.
    tail_event = (len(rows),) if open_support else ()
    sizes = range(len(rows) + 1) if open_support else range(1, len(rows))
    for size in sizes:
        if best == ceiling:
            break
        for named in combinations(range(len(rows)), size):
            event = named + tail_event
            high = min(sum(left[i][1] for i in event),
                       1 - left_lower + sum(left[i][0] for i in event))
            low = max(sum(right[i][0] for i in event),
                      1 - right_upper + sum(right[i][1] for i in event))
            if high - low > best:
                best, chosen = high - low, event
                if best == ceiling:
                    break
    if open_support:
        chosen = tuple(i for i in chosen if i < len(rows)) + (len(rows),)
    chosen_set = set(chosen)
    rest = tuple(i for i in ids if i not in chosen_set)
    p = extreme_law(left, chosen + rest)
    q = extreme_law(right, rest + chosen)
    if 1 - sum(min(a, b) for a, b in zip(p, q)) != best or sum(p[i] - q[i] for i in chosen) != best:
        raise ArithmeticError("attaining laws disagree with the interval bound")
    result = dict(advantage_upper=str(best), accepting_row_indices=[i for i in chosen if i < len(rows)],
                  attaining_left=list(map(str, p[:len(rows)])), attaining_right=list(map(str, q[:len(rows)])))
    if open_support:
        # Canonical maximizing test accepts the left-only tail and rejects the right-only tail.
        result["unlisted_witness"] = dict(left_mass=str(p[-2]), right_mass=str(q[-1]),
                                          left_history_accepted=True, right_history_accepted=False)
    return result


def timing_region(row):
    key = history_key(row["rounds"])
    ticks = row["first_tick"]
    if not isinstance(ticks, list) or len(ticks) != 2 or any(type(t) is not int for t in ticks):
        raise ValueError("first_tick must be a half-open integer interval")
    start, end = ticks
    offsets = row["offsets"]
    if (start < 0 or end <= start or not isinstance(offsets, list) or len(offsets) != len(key)
            or any(t is not None and type(t) is not int for t in offsets)):
        raise ValueError("invalid timestamp interval or offsets")
    timed = [t for t in offsets if t is not None]
    if timed:
        if timed[0] != 0 or start + min(timed) < 0:
            raise ValueError("first observed offset must be zero and absolute ticks nonnegative")
    elif (start, end) != (0, 1):
        raise ValueError("an untimed history must use [0, 1]")
    return (key, tuple(offsets)), start, end


def timing_bands(data):
    """Sweep the first timestamp while preserving each complete relative-time history."""
    if not isinstance(data, dict) or set(data) - {"partial"} != {"left", "right"}:
        raise ValueError("expected left and right timing-band laws")
    partial = data.get("partial", False)
    if type(partial) is not bool:
        raise ValueError("partial must be a boolean")
    events = defaultdict(dict)
    totals = []
    for side, name in enumerate(("left", "right")):
        total = Fraction(0)
        if not isinstance(data[name], list):
            raise ValueError("each timing-band law must be a list")
        for row in data[name]:
            if not isinstance(row, dict) or set(row) != {"first_tick", "offsets", "rounds", "mass"}:
                raise ValueError("expected first_tick, offsets, rounds and mass")
            key, start, end = timing_region(row)
            if type(row["mass"]) not in (str, int):
                raise ValueError("mass must be an exact probability")
            mass = Fraction(row["mass"])
            if mass < 0:
                raise ValueError("negative mass")
            total += mass
            if mass:
                per_tick = mass / (end - start)
                changes = events[key]
                changes.setdefault(start, [0, 0])[side] += per_tick
                changes.setdefault(end, [0, 0])[side] -= per_tick
        if total > 1 or (not partial and total != 1):
            raise ValueError("complete laws must sum to one and partial laws to at most one")
        totals.append(total)
    common = Fraction(0)
    bands = histories = 0
    for changes in events.values():
        left = right = previous = 0
        for tick, (delta_left, delta_right) in sorted(changes.items()):
            if tick > previous and (left or right):
                width = tick - previous
                common += width * min(left, right)
                histories += width
                bands += 1
            left += delta_left
            right += delta_right
            previous = tick
    result = dict(left_mass=str(totals[0]), right_mass=str(totals[1]), represented_histories=histories,
                  bands=bands, common_mass=str(common), advantage_upper=str(1-common))
    if totals == [1, 1]:
        result["exact_advantage"] = result["advantage_upper"]
    return result


def band_capacity(arm, width):
    if not isinstance(arm, dict) or set(arm) != {"mass_floor", "tick_cap"}:
        raise ValueError("each arm needs mass_floor and tick_cap")
    if any(type(v) not in (int, str) for v in arm.values()):
        raise ValueError("probabilities must be integers or exact strings")
    floor, cap = Fraction(arm["mass_floor"]), Fraction(arm["tick_cap"])
    if not (0 <= floor <= 1 and 0 <= cap <= 1 and floor <= width * cap):
        raise ValueError("infeasible mass floor or tick cap")
    return floor, cap


def capacity_credit(width, left, right):
    # The sum of the two positive parts is affine between the two breakpoints.
    floor_left, cap_left = left
    floor_right, cap_right = right
    candidates = {0, width}
    corners = []
    if cap_left:
        corners.append(floor_left / cap_left)
    if cap_right:
        corners.append(width - floor_right / cap_right)
    for corner in corners:
        lower = corner.numerator // corner.denominator
        candidates.update((lower, min(width, lower + 1)))
    def credit(k):
        return max(0, floor_left-k*cap_left) + max(0, floor_right-(width-k)*cap_right)

    value, split = min((credit(k), k) for k in candidates)
    if (split and credit(split-1) < value) or (split < width and credit(split+1) < value):
        raise ArithmeticError("split failed the local minimum check")
    return value, split


def timing_capacities(rows):
    """Bound overlap using total mass floors and per-history ceilings on disjoint bands."""
    if not isinstance(rows, list):
        raise ValueError("expected a list of disjoint timing bands")
    regions = defaultdict(list)
    splits = []
    common = Fraction(0)
    left_total = right_total = Fraction(0)
    for row in rows:
        if not isinstance(row, dict) or set(row) != {"rounds", "offsets", "first_tick", "left", "right"}:
            raise ValueError("expected rounds, offsets, first_tick, left and right")
        key, start, end = timing_region(row)
        regions[key].append((start, end))
        width = end - start
        left = band_capacity(row["left"], width)
        right = band_capacity(row["right"], width)
        left_total += left[0]
        right_total += right[0]
        credit, split = capacity_credit(width, left, right)
        common += credit
        splits.append(split)
    if left_total > 1 or right_total > 1:
        raise ValueError("total floors exceed unit probability")
    for intervals in regions.values():
        intervals.sort()
        if any(a[1] > b[0] for a, b in zip(intervals, intervals[1:])):
            raise ValueError("capacity bands must be disjoint")
    return dict(common_mass_lower=str(common), advantage_upper=str(1-common), minimizing_splits=splits)


def probe_menu(plan):
    if "probe_sequences" not in plan:
        return None
    sequences = plan["probe_sequences"]
    if not isinstance(sequences, list) or not sequences or not all(isinstance(seq, list) for seq in sequences):
        raise ValueError("probe_sequences must be a nonempty list of ordered signal lists")
    menu = {}
    for seq in sequences:
        node = menu
        for signal in seq:
            action = json.dumps(signal, sort_keys=True, separators=(",", ":"), allow_nan=False)
            node = node.setdefault(action, {})
    return menu


@dataclass
class ProbeStepCaps:
    upper: Fraction = Fraction(1)
    joint_upper: Fraction = Fraction(1)
    children: dict = field(default_factory=dict)


def probe_step_caps(arm, menu):
    root = ProbeStepCaps()
    if "probe_step_caps" not in arm:
        return root
    entries = arm["probe_step_caps"]
    if menu is None or not isinstance(entries, list):
        raise ValueError("probe_step_caps needs a probe menu and a list of prefix caps")
    declared = set()
    for entry in entries:
        if (not isinstance(entry, dict) or set(entry) not in ({"prefix", "upper"},
                {"prefix", "joint_upper"}, {"prefix", "upper", "joint_upper"})
                or not isinstance(entry["prefix"], list) or not entry["prefix"]
                or any(not isinstance(entry[k], str) for k in entry if k != "prefix")):
            raise ValueError("each step cap needs a nonempty probe prefix and an exact upper probability")
        upper = Fraction(entry.get("upper", "1"))
        joint = Fraction(entry.get("joint_upper", "1"))
        path = tuple(json.dumps(q, sort_keys=True, separators=(",", ":"), allow_nan=False) for q in entry["prefix"])
        if path in declared or not 0 <= upper <= 1 or not 0 <= joint <= 1:
            raise ValueError("step caps need distinct prefixes and probabilities in [0, 1]")
        declared.add(path)
        node, choices = root, menu
        for action in path:
            if action not in choices:
                raise ValueError("step cap is outside the probe menu")
            node = node.children.setdefault(action, ProbeStepCaps())
            choices = choices[action]
        node.upper = upper
        node.joint_upper = joint
    return root


@dataclass
class ProbePrefix:
    menu: dict
    children: dict = field(default_factory=dict)
    mass: list = field(default_factory=lambda: [0, 0])
    credit: Fraction = Fraction(0)


def adaptive_batch_credit(left, right, nl, nr, menu, step_caps=None):
    root = ProbePrefix(menu)
    nodes = [root]
    for side, histories in enumerate((left, right)):
        for ((metadata, offsets), anchor), weight in histories.items():
            node = root
            limits = step_caps[side] if step_caps is not None else None
            path_upper = Fraction(1)
            node.mass[side] += weight
            for row, offset in zip(metadata, offsets):
                signal = row[0]
                if signal not in node.menu:
                    break
                if limits is not None:
                    limits = limits.children.get(signal)
                    if limits is not None:
                        path_upper = min(path_upper*limits.upper, limits.joint_upper)
                        if not path_upper:
                            raise ValueError("recorded prefix contains a zero-probability step")
                key = (row, None if offset is None else anchor+offset)
                if key not in node.children:
                    child = ProbePrefix(node.menu[signal])
                    node.children[key] = child
                    nodes.append(child)
                node = node.children[key]
                node.mass[side] += weight/path_upper
    # Descendants were inserted after their parents. Accumulate their
    # credits before comparing the reader's available actions at each node.
    for node in reversed(nodes):
        l, r = node.mass
        stop = min(l*nr, r*nl)
        totals = Counter()
        for (row, _), child in node.children.items():
            totals[row[0]] += child.credit
        if len(totals) == len(node.menu):
            node.credit = min(stop, min(totals.values(), default=stop))
        # An enabled but unrecorded probe contributes zero.
    return Fraction(root.credit, nl*nr)


def probe_caps(arm, menu):
    """A declared cap applies before the assignment and before seeing the capture."""
    entries = arm.get("first_probe_caps", [])
    if not isinstance(entries, list):
        raise ValueError("first_probe_caps must list probe and upper pairs")
    caps = {}
    for entry in entries:
        if not isinstance(entry, dict) or set(entry) != {"probe", "upper"}:
            raise ValueError("each first-probe cap needs a probe and upper")
        key = json.dumps(entry["probe"], sort_keys=True, separators=(",", ":"), allow_nan=False)
        if key not in menu or key in caps:
            raise ValueError("first-probe caps need distinct root probes")
        raw = entry["upper"]
        if isinstance(raw, str):
            raw = [raw]*arm["planned"]
        if not isinstance(raw, list) or len(raw) != arm["planned"] or any(not isinstance(x, str) for x in raw):
            raise ValueError("upper must be an exact string or one exact string per planned slot")
        caps[key] = [Fraction(x) for x in raw]
        if any(not 0 <= u <= 1 for u in caps[key]):
            raise ValueError("slot inclusion upper must lie in [0, 1]")
    return caps


def capture_batches(arm, rows, menu, stratified):
    n, width = arm["planned"], arm["batch_size"]
    if n % width or not isinstance(rows, list) or len(rows) != n:
        raise ValueError("supply every planned slot in whole batches, using null for missing captures")
    if stratified:
        assigned = arm["first_probes"]
        if not menu or not isinstance(assigned, list) or len(assigned) != n:
            raise ValueError("first_probes needs one planned root signal per slot and a nonempty probe menu")
        keys = [json.dumps(q, sort_keys=True, separators=(",", ":"), allow_nan=False) for q in assigned]
        if any(key not in menu for key in keys):
            raise ValueError("assigned signal is outside the root probe menu")
    else:
        keys = [None]*n
    caps = probe_caps(arm, menu) if "first_probe_caps" in arm else None
    batches = []
    for start in range(0, n, width):
        sizes = Counter(keys[start:start+width])
        histograms = {key: Counter() for key in sizes}
        for i in range(start, start+width):
            key = keys[i]
            weight = 1
            if caps is not None:
                upper = caps[key][i] if key in caps else Fraction(1)
                if upper == 0:
                    raise ValueError("assigned probe has zero declared inclusion probability")
                weight = 1/upper
            if rows[i] is not None:
                histograms[key][observed_history(rows[i])] += weight
        batches.append({key: (width if caps is not None else size, histograms[key]) for key, size in sizes.items()})
    return batches


def batch_audit(plan, samples):
    """Lower-bound complete-history overlap from preassigned capture batches."""
    if not isinstance(plan, dict) or set(plan) - {"average_gap_slack", "probe_sequences"} != {"batch_alpha", "left", "right"}:
        raise ValueError("expected batch_alpha and two fixed arm designs")
    if not isinstance(plan["batch_alpha"], str) or not 0 < (alpha := Fraction(plan["batch_alpha"])) < 1:
        raise ValueError("batch_alpha must be an exact probability string in (0, 1)")
    if not isinstance(samples, dict) or set(samples) != {"left", "right"}:
        raise ValueError("expected both ordered arm samples")
    raw_slack = plan.get("average_gap_slack", "0")
    if not isinstance(raw_slack, str) or not 0 <= (slack := Fraction(raw_slack)) <= 1:
        raise ValueError("average_gap_slack must be an exact probability string in [0, 1]")
    menu = probe_menu(plan)
    arms = [plan[side] for side in ("left", "right")]
    if not all(isinstance(arm, dict) for arm in arms):
        raise ValueError("supply two fixed arm designs")
    stratified = any("first_probes" in arm for arm in arms)
    fields = {"planned", "batch_size", "first_probes"} if stratified else {"planned", "batch_size"}
    step_caps = tuple(probe_step_caps(arm, menu) for arm in arms)
    fields_allowed = {"probe_step_caps", "first_probe_caps"} if stratified else {"probe_step_caps"}
    batches, report = {}, {}
    for side in ("left", "right"):
        arm, rows = plan[side], samples[side]
        if (set(arm) - fields_allowed) != fields or any(type(arm[k]) is not int or arm[k] <= 0 for k in ("planned", "batch_size")):
            raise ValueError("supply positive planned and batch_size and matching assignment modes in both arms")
        batches[side] = capture_batches(arm, rows, menu, stratified)
        report[side] = dict(attempts=arm["planned"], inconclusive=rows.count(None))
    if len(batches["left"]) != len(batches["right"]):
        raise ValueError("the arms must have the same number of batches")
    common = []
    for left_groups, right_groups in zip(batches["left"], batches["right"]):
        if stratified:
            credits = []
            for action, continuation in menu.items():
                if action not in left_groups or action not in right_groups:
                    credits.append(Fraction(0))
                    break
                nl, left = left_groups[action]
                nr, right = right_groups[action]
                credits.append(adaptive_batch_credit(left, right, nl, nr, {action: continuation}, step_caps))
            common.append(min(Fraction(1), min(credits)))
        else:
            nl, left = left_groups[None]
            nr, right = right_groups[None]
            if menu is None:
                shared = sum(min(left[h]*nr, right[h]*nl) for h in left.keys() & right.keys())
                common.append(Fraction(shared, nl*nr))
            else:
                common.append(adaptive_batch_credit(left, right, nl, nr, menu, step_caps))
    # At the fixed endpoint, AM-GM bounds the product of predictable denominators.
    product = alpha
    for credit in common:
        product *= 1+credit
    grid = 1 << 32
    low, high = 0, grid
    while high-low > 1:
        mid = (low+high)//2
        if (1+Fraction(mid, grid))**len(common) <= product:
            low = mid
        else:
            high = mid
    report.update(batch_overlap=list(map(str, common)), confidence_level=str(1-alpha),
                  advantage_confidence_upper=str(min(1, 1-Fraction(low, grid)+slack)))
    if "average_gap_slack" in plan:
        report["average_gap_slack"] = str(slack)
    return report


def paired_upper(n, mismatches, alpha):
    """Round the one-sided exact binomial upper limit outward on a dyadic grid."""
    if mismatches == n:
        return Fraction(1)
    grid = 1 << 32
    low, high = 0, grid
    denominator = grid ** n
    while high - low > 1:
        mid = (high + low) // 2
        other = grid - mid
        term = other ** n
        cumulative = term
        for j in range(1, mismatches + 1):
            term = term * (n - j + 1) * mid // (j * other)
            cumulative += term
        if cumulative * alpha.denominator <= denominator * alpha.numerator:
            high = mid
        else:
            low = mid
    return Fraction(high, grid)


def anytime_upper(attempts, misses, alpha, stake):
    """Invert the prefix crossing test, rounding the endpoint outward."""
    grid = 1 << 32
    low, high = 0, grid
    denominator = stake.denominator * grid
    threshold = alpha.denominator * denominator ** attempts
    while high-low > 1:
        mid = (low+high)//2
        hit_factor = denominator + stake.numerator*mid
        miss_factor = hit_factor - stake.numerator*grid
        capital = alpha.numerator * hit_factor ** (attempts-misses) * miss_factor ** misses
        if capital >= threshold:
            high = mid
        else:
            low = mid
    return Fraction(high, grid)


def audit_regions(bands):
    if not isinstance(bands, list):
        raise ValueError("bands must be a list")
    regions = defaultdict(list)
    total_cap = Fraction(0)
    for band in bands:
        if not isinstance(band, dict) or set(band)-{"tick_cap"} != {"rounds", "offsets", "first_tick"}:
            raise ValueError("expected a timing region with an optional common tick_cap")
        key, start, end = timing_region(band)
        tick_cap = band.get("tick_cap", 1)
        if type(tick_cap) not in (str, int):
            raise ValueError("tick_cap must be an exact probability")
        cap = Fraction(tick_cap)
        if not 0 <= cap <= 1:
            raise ValueError("tick_cap must lie between zero and one")
        regions[key].append((start, end))
        total_cap += (end-start)*cap
    for key, intervals in regions.items():
        merged = []
        for start, end in sorted(intervals):
            if merged and start < merged[-1][1]:
                raise ValueError("audit bands must be disjoint")
            if merged and start == merged[-1][1]:
                merged[-1] = (merged[-1][0], end)
            else:
                merged.append((start, end))
        regions[key] = merged
    return regions, total_cap


def observed_history(rounds):
    if not isinstance(rounds, list):
        raise ValueError("expected a complete observed round list or null")
    metadata, offsets = [], []
    anchor = None
    for event in rounds:
        if not isinstance(event, dict) or set(event) != {"signal", "public", "private"}:
            raise ValueError("invalid observed round")
        public = event["public"]
        if not isinstance(public, dict) or set(public) != {"observation", "tick"}:
            raise ValueError("expected observation and tick in each public record")
        tick = public["tick"]
        if tick is not None and (type(tick) is not int or tick < 0):
            raise ValueError("ticks must be nonnegative integers or null")
        if anchor is None and tick is not None:
            anchor = tick
        offsets.append(None if tick is None else tick-anchor)
        metadata.append(dict(event, public=public["observation"]))
    anchor = 0 if anchor is None else anchor
    return (history_key(metadata), tuple(offsets)), anchor


def region_covers(regions, key, start, end):
    intervals = regions.get(key, ())
    idx = bisect_right(intervals, (start+1,))-1
    return idx >= 0 and end <= intervals[idx][1]


def in_audit_region(row, regions):
    if isinstance(row, list):
        key, anchor = observed_history(row)
        return region_covers(regions, key, anchor, anchor+1)
    if not isinstance(row, dict) or set(row) != {"possible_bands"} or not isinstance(row["possible_bands"], list):
        raise ValueError("expected an observed round list or possible_bands")
    candidates = row["possible_bands"]
    if not candidates:
        raise ValueError("possible_bands must describe at least one possible history")
    covered = True
    for candidate in candidates:
        if not isinstance(candidate, dict) or set(candidate) != {"rounds", "offsets", "first_tick"}:
            raise ValueError("expected a complete timing region in possible_bands")
        key, start, end = timing_region(candidate)
        if not region_covers(regions, key, start, end):
            covered = False
    return covered


def audit_configuration(arm, n):
    stake = None
    if not isinstance(arm, dict) or not isinstance(arm.get("alpha"), str):
        raise ValueError("each arm needs an exact alpha string")
    rule = set(arm) - {"alpha", "hit_inflation_upper"}
    alpha = Fraction(arm["alpha"])
    if not 0 < alpha < 1:
        raise ValueError("supply a valid error probability")
    if rule == {"planned"}:
        if type(arm["planned"]) is not int or not n or arm["planned"] != n:
            raise ValueError("supply every planned attempt")
    elif rule == {"stake"}:
        if not isinstance(arm["stake"], str) or not 0 < (stake := Fraction(arm["stake"])) <= 1:
            raise ValueError("stake must be an exact string in (0, 1]")
    else:
        raise ValueError("choose either a fixed planned count or a stake for sequential sampling")
    declared = arm.get("hit_inflation_upper", "0")
    if not isinstance(declared, str) or not 0 <= (inflation := Fraction(declared)) <= 1:
        raise ValueError("hit_inflation_upper must be an exact probability string")
    return alpha, stake, inflation


def audit_evidence(arm, sample, discovering=False):
    if isinstance(sample, list):
        alpha, stake, inflation = audit_configuration(arm, len(sample))
        return sample, len(sample), alpha, stake, inflation, dict(attempts=len(sample), inconclusive=sample.count(None))
    if not isinstance(sample, dict) or set(sample) != {"attempts_upper", "retained"}:
        raise ValueError("supply an attempt list or an upper count and retained records")
    if discovering:
        raise ValueError("unordered retained records require predeclared targets")
    upper, retained = sample["attempts_upper"], sample["retained"]
    if not isinstance(retained, list) or type(upper) is not int or upper < len(retained):
        raise ValueError("attempts_upper must cover every retained record")
    rows, seen = [], set()
    for record in retained:
        if not isinstance(record, dict) or set(record) != {"attempt_id", "history"}:
            raise ValueError("each retained record needs an attempt_id and history")
        attempt = record["attempt_id"]
        if not isinstance(attempt, str) or not attempt or attempt in seen:
            raise ValueError("attempt identifiers must be distinct nonempty strings within the arm")
        seen.add(attempt)
        rows.append(record["history"])
    alpha, stake, inflation = audit_configuration(arm, upper)
    info = dict(attempts_upper=upper, retained=len(rows), retained_inconclusive=rows.count(None))
    return rows, upper, alpha, stake, inflation, info


def audit_floor(n, hits, alpha, stake, inflation):
    if hits == 0:
        return Fraction(0)
    if stake is None:
        upper = paired_upper(n, n-hits, alpha)
    else:
        upper = anytime_upper(n, n-hits, alpha, stake)
    return max(Fraction(0), 1-upper-inflation)


def discovered_atom_floors(rows, alpha, stake, inflation, key_for=observed_history):
    if stake is None:
        raise ValueError("online discovery requires a sequential stake")
    first, repeats = {}, defaultdict(int)
    for attempt, row in enumerate(rows, 1):
        if row is None:
            continue
        key = key_for(row)
        if key is None:
            continue
        if key in first:
            repeats[key] += 1
        else:
            first[key] = attempt
    report, floors = [], {}
    for rank, (key, attempt) in enumerate(first.items(), 1):
        # The rank budget is fixed before its history is named.
        allocation = alpha/(rank*(rank+1))
        n = len(rows)-attempt
        floors[key] = audit_floor(n, repeats[key], allocation, stake, inflation)
        report.append(dict(discovery_attempt=attempt, subsequent_attempts=n, hits=repeats[key],
                           alpha=str(allocation), mass_floor=str(floors[key])))
    return floors, dict(attempts=len(rows), inconclusive=rows.count(None), discoveries=report)


def atom_audit(plan, samples, *, key_functions=None):
    report, _ = atom_mass_floors(plan, samples, key_functions)
    return report


def atom_mass_floors(plan, samples, key_functions=None):
    discovering = isinstance(plan, dict) and plan.get("discover") is True
    selector = "discover" if discovering else "histories"
    if not isinstance(plan, dict) or set(plan) != {selector, "left", "right"}:
        raise ValueError("choose predeclared histories or discover=true and supply both arm configurations")
    if not isinstance(samples, dict) or set(samples) != {"left", "right"}:
        raise ValueError("expected two attempt lists")
    if not discovering:
        histories = plan["histories"]
        if not isinstance(histories, list) or not histories:
            raise ValueError("predeclare at least one complete history")
        keys = [observed_history(row) for row in histories]
        if len(set(keys)) != len(keys):
            raise ValueError("predeclared histories must be distinct")
    result, floors = {}, {}
    total_alpha = Fraction(0)
    for side in ("left", "right"):
        rows, n, alpha, stake, inflation, info = audit_evidence(plan[side], samples[side], discovering)
        total_alpha += alpha
        key_for = observed_history if key_functions is None else key_functions[side]
        if discovering:
            floors[side], result[side] = discovered_atom_floors(rows, alpha, stake, inflation,key_for)
            continue
        counts = dict.fromkeys(keys, 0)
        for row in rows:
            if row is not None:
                key = key_for(row)
                if key in counts:
                    counts[key] += 1
        floors[side] = {key: audit_floor(n, counts[key], alpha/len(keys), stake, inflation) for key in keys}
        result[side] = dict(**info, hits=list(counts.values()),
                            mass_floors=list(map(str, floors[side].values())), alpha_per_history=str(alpha/len(keys)))
    if total_alpha >= 1:
        raise ValueError("the two error probabilities must sum to less than one")
    shared = floors["left"].keys() & floors["right"].keys()
    credit = sum(min(floors["left"][key], floors["right"][key]) for key in shared)
    empty = any(sum(arm.values()) > 1 for arm in floors.values())
    result.update(confidence_level=str(1-total_alpha), confidence_region_empty=empty,
                  advantage_confidence_upper=str(1 if empty else 1-credit))
    return result, floors


def prefix_audit(plan, samples):
    if not isinstance(plan, dict) or set(plan) != {"cut", "prefixes", "left", "right"}:
        raise ValueError("expected a round cut, prefix rows and two sampling configurations")
    cut = plan["cut"]
    if type(cut) is not int or cut < 1 or not isinstance(plan["prefixes"], list):
        raise ValueError("expected a positive round cut and prefix list")
    overlaps = {}
    histories = []
    for row in plan["prefixes"]:
        if not isinstance(row, dict) or "rounds" not in row:
            raise ValueError("each prefix row needs observed rounds")
        rounds = row["rounds"]
        key = observed_history(rounds)
        if len(rounds) > cut or key in overlaps:
            raise ValueError("prefixes must be distinct and within the cut")
        if len(rounds) < cut and set(row) == {"rounds"}:
            overlap = Fraction(1)  # This class contains only its stopped history.
        elif len(rounds) == cut and set(row) == {"rounds", "continuation_overlap"}:
            raw = row["continuation_overlap"]
            if not isinstance(raw, str) or not 0 <= (overlap := Fraction(raw)) <= 1:
                raise ValueError("continuation_overlap must be an exact probability string")
        else:
            raise ValueError("supply a continuation overlap exactly for rows reaching the cut")
        histories.append(rounds)
        overlaps[key] = overlap

    def prefix_key(sample):
        if isinstance(sample, dict) and set(sample) == {"prefix"}:
            rounds = sample["prefix"]
            if not isinstance(rounds, list) or len(rounds) != cut:
                raise ValueError("a prefix-only witness must reach the cut")
        elif isinstance(sample, list):
            observed_history(sample)
            rounds = sample[:cut]
        else:
            raise ValueError("expected a complete stopped history or certified prefix")
        return observed_history(rounds)

    atom_plan = dict(histories=histories, left=plan["left"], right=plan["right"])
    result, floors = atom_mass_floors(atom_plan, samples, dict(left=prefix_key, right=prefix_key))
    credits = [min(floors["left"][key], floors["right"][key]) * overlap for key, overlap in overlaps.items()]
    result.update(prefix_credits=list(map(str, credits)),
                  advantage_confidence_upper=str(1 if result["confidence_region_empty"] else 1 - sum(credits)))
    return result


def group_audit(plan, samples):
    if not isinstance(plan, dict) or set(plan)-{"conditional_overlap_floor"} != {"bands", "left", "right"}:
        raise ValueError("expected a plan with bands, left and right")
    if not isinstance(samples, dict) or set(samples) != {"left", "right"}:
        raise ValueError("expected two separate lists of attempted histories")
    regions, cap = audit_regions(plan["bands"])
    raw = plan.get("conditional_overlap_floor", "0")
    if not isinstance(raw, str) or not 0 <= (overlap := Fraction(raw)) <= 1:
        raise ValueError("conditional_overlap_floor must be an exact probability string")
    width = sum(end-start for intervals in regions.values() for start, end in intervals)
    if width == 1:
        overlap = Fraction(1)
    alpha_total, floors = Fraction(0), []
    result = {"total_cap": str(cap), "conditional_overlap_floor": str(overlap)}
    empty = False
    for side in ("left", "right"):
        arm = plan[side]
        rows, n, alpha, stake, inflation, info = audit_evidence(arm, samples[side])
        hits = sum(in_audit_region(row, regions) for row in rows if row is not None)
        floor = audit_floor(n, hits, alpha, stake, inflation)
        result[side] = dict(**info, confirmed_hits=hits, mass_floor=str(floor),
                            hit_inflation_upper=str(inflation))
        if stake is not None:
            result[side]["stake"] = str(stake)
        alpha_total += alpha
        floors.append(floor)
        empty |= floor > cap
    if alpha_total >= 1:
        raise ValueError("the two error probabilities must sum to less than one")
    common = max(0, sum(floors)-cap, min(floors)*overlap)
    result.update(confidence_level=str(1-alpha_total), confidence_region_empty=empty,
                  advantage_confidence_upper=str(1 if empty else 1-common))
    return result


def ticket_map(spec):
    if not isinstance(spec, dict) or set(spec) != {"width", "rows"}:
        raise ValueError("ticket map needs width and rows")
    width, rows = spec["width"], spec["rows"]
    if type(width) is not int or width <= 0 or not isinstance(rows, list):
        raise ValueError("invalid ticket domain or row list")
    nominal, ranges = [], []
    for row in rows:
        if not isinstance(row, dict) or set(row) != {"tickets", "rounds", "offsets", "first_tick"}:
            raise ValueError("expected a ticket range and a complete timed history template")
        tickets = row["tickets"]
        if not isinstance(tickets, list) or len(tickets)!=2 or any(type(i) is not int for i in tickets):
            raise ValueError("tickets must be a half-open integer interval")
        lo, hi = tickets
        key, start, end = timing_region(row)
        if not 0 <= lo < hi <= width or end-start not in (1,hi-lo):
            raise ValueError("each ticket range needs a constant or unit-stride first tick")
        nominal.append(dict(rounds=row["rounds"], offsets=row["offsets"], first_tick=row["first_tick"],
                            mass=str(Fraction(hi-lo,width))))
        ranges.append((lo,hi,key,start,end-start>1))
    ranges.sort(key=lambda item: item[0])
    if any(prev[1]>nxt[0] for prev,nxt in zip(ranges,ranges[1:])):
        raise ValueError("a ticket cannot nominate multiple histories in one arm")
    return width, ranges, nominal


def ticket_nominee(ticket, ranges):
    index = bisect_right(ranges,(ticket+1,))-1
    if index < 0:
        return None
    lo, hi, key, start, moving = ranges[index]
    if ticket >= hi:
        return None
    return key, start+(ticket-lo if moving else 0)


def ticket_hit(row, width, ranges, other=None):
    if row is None:
        return False
    if not isinstance(row, dict) or set(row) != {"ticket", "history"}:
        raise ValueError("expected a witnessed ticket and exact history or null")
    ticket = row["ticket"]
    if type(ticket) is not int or not 0 <= ticket < width:
        raise ValueError("ticket outside the declared domain")
    history = observed_history(row["history"])
    return (ticket_nominee(ticket,ranges) == history and
            (other is None or ticket_nominee(ticket,other) == history))


def prediction_key(row, width, ranges):
    if not isinstance(row, dict) or set(row)-{"history"} != {"ticket"}:
        raise ValueError("expected a witnessed ticket with an optional exact history")
    ticket = row["ticket"]
    if type(ticket) is not int or not 0 <= ticket < width:
        raise ValueError("ticket outside the declared domain")
    if row.get("history") is not None:
        observed_history(row["history"])
    return ticket_nominee(ticket,ranges)


def prediction_audit(plan, samples):
    if not isinstance(plan, dict) or set(plan) != {"tickets", "predictions", "left", "right"}:
        raise ValueError("expected ticket maps, prediction targets and two arm configurations")
    if not isinstance(plan["tickets"], dict) or set(plan["tickets"]) != {"left","right"}:
        raise ValueError("expected two ticket maps")
    targets = plan["predictions"]
    if not isinstance(targets,dict) or set(targets) not in ({"histories"},{"discover"}):
        raise ValueError("predeclare predicted histories or select online discovery")
    if not isinstance(samples, dict) or set(samples) != {"left","right"}:
        raise ValueError("expected evidence from both arms")
    eligible = None
    if "histories" in targets:
        if not isinstance(targets["histories"],list):
            raise ValueError("histories must be a list")
        eligible = {observed_history(row) for row in targets["histories"]}
    atom_plan, keys, errors = dict(targets), {}, {}
    extra_alpha = Fraction(0)
    checks = {}
    for side in ("left","right"):
        if plan["tickets"][side] is None:
            # A certified actual history supplies an ordinary atom floor on this arm.
            keys[side] = observed_history
            atom_plan[side] = plan[side]
            errors[side] = Fraction(0)
            continue
        width, ranges, _ = ticket_map(plan["tickets"][side])
        keys[side] = lambda row, width=width, ranges=ranges: prediction_key(row,width,ranges)
        arm = plan[side]
        if not isinstance(arm, dict) or len(set(arm) & {"mismatch_upper","check_alpha"}) != 1:
            raise ValueError("choose one certified mismatch_upper or a check_alpha per arm")
        atom_plan[side] = {k:v for k,v in arm.items() if k not in {"mismatch_upper","check_alpha"}}
        if "mismatch_upper" in arm:
            raw = arm["mismatch_upper"]
            if not isinstance(raw,str) or not 0 <= (bound := Fraction(raw)) <= 1:
                raise ValueError("mismatch_upper must be an exact probability string")
            errors[side] = bound
        else:
            raw = arm["check_alpha"]
            if not isinstance(raw,str) or not 0 < (alpha := Fraction(raw)) < 1:
                raise ValueError("check_alpha must be an exact probability strictly between zero and one")
            extra_alpha += alpha
            rows,n,_,stake,inflation,_ = audit_evidence(atom_plan[side],samples[side],targets.get("discover") is True)
            safe = 0
            for row in rows:
                if row is not None:
                    predicted = keys[side](row)
                    unscored = predicted is None or (eligible is not None and predicted not in eligible)
                    if unscored or (row.get("history") is not None and predicted == observed_history(row["history"])):
                        safe += 1
            errors[side] = 1-audit_floor(n,safe,alpha,stake,inflation)
            checks[side] = dict(confirmed_safe=safe, alpha=str(alpha))
    result, floors = atom_mass_floors(atom_plan, samples, keys)
    confidence = Fraction(result["confidence_level"])-extra_alpha
    if confidence <= 0:
        raise ValueError("all error probabilities must sum to less than one")
    for side in ("left","right"):
        result[side]["mismatch_upper"] = str(errors[side])
        if side in checks:
            result[side]["mismatch_check"] = checks[side]
    predicted_upper = Fraction(result["advantage_confidence_upper"])
    shared = floors["left"].keys() & floors["right"].keys()
    corrected_credit = sum(max(0, min(floors["left"][key] - errors["left"],
                                      floors["right"][key] - errors["right"])) for key in shared)
    if result["confidence_region_empty"]:
        corrected_credit = 0
    upper = min(1 - corrected_credit, predicted_upper + sum(errors.values()))
    result.update(corrected_common_mass_floor=str(corrected_credit),
                  prediction_common_mass_floor=str(1-predicted_upper), confidence_level=str(confidence),
                  advantage_confidence_upper=str(upper))
    return result


def ticket_audit(plan, samples):
    if isinstance(plan, dict) and "predictions" in plan:
        return prediction_audit(plan,samples)
    if not isinstance(plan, dict) or set(plan)-{"ticket_excess_upper"} != {"tickets", "left", "right"}:
        raise ValueError("expected two ticket maps and arm configurations")
    if not isinstance(plan["tickets"], dict) or set(plan["tickets"]) != {"left", "right"}:
        raise ValueError("expected left and right ticket maps")
    if not isinstance(samples, dict) or set(samples) != {"left", "right"}:
        raise ValueError("expected left and right ticket samples")
    relative = "ticket_excess_upper" in plan
    if relative:
        raw = plan["ticket_excess_upper"]
        if not isinstance(raw,str) or not 0 <= (excess := Fraction(raw)) <= 1:
            raise ValueError("ticket_excess_upper must be an exact probability string")
    maps = {side: ticket_map(spec) for side,spec in plan["tickets"].items()}
    nominal, result = {}, {}
    total_alpha, floors = Fraction(0), {}
    for side in ("left", "right"):
        width, ranges, nominal[side] = maps[side]
        other = maps["right" if side == "left" else "left"][1] if relative else None
        rows, n, alpha, stake, inflation, info = audit_evidence(plan[side],samples[side])
        hits = sum(ticket_hit(row,width,ranges,other) for row in rows)
        floors[side] = audit_floor(n,hits,alpha,stake,inflation)
        total_alpha += alpha
        result[side] = dict(**info, confirmed_hits=hits, mass_floor=str(floors[side]),
                            hit_inflation_upper=str(inflation))
    if total_alpha >= 1:
        raise ValueError("the two error probabilities must sum to less than one")
    if relative:
        credit = max(0, sum(floors.values())-1-excess)
        result.update(ticket_excess_upper=str(excess), confidence_level=str(1-total_alpha),
                      advantage_confidence_upper=str(1-credit))
        return result
    table = timing_bands(dict(**nominal,partial=True))
    credit = Fraction(table["common_mass"])
    empty = False
    for side in ("left", "right"):
        budget = Fraction(table[side+"_mass"])
        empty |= floors[side] > budget
        credit -= budget-floors[side]
        result[side]["nominated_mass"] = str(budget)
    result.update(nominal_common_mass=table["common_mass"], confidence_level=str(1-total_alpha),
                  confidence_region_empty=empty, advantage_confidence_upper=str(1 if empty else 1-max(0,credit)))
    return result


def paired_advantage(data):
    required = {"planned_pairs", "alpha", "pairs"}
    if not isinstance(data, dict) or set(data) - {"audit_error_upper"} != required:
        raise ValueError("expected planned_pairs, alpha and pairs")
    n, rows = data["planned_pairs"], data["pairs"]
    if type(n) is not int or n < 1 or not isinstance(rows, list) or len(rows) != n:
        raise ValueError("supply every planned pair, including inconclusive attempts")
    if not isinstance(data["alpha"], str):
        raise ValueError("alpha must be an exact probability string")
    alpha = Fraction(data["alpha"])
    if not 0 < alpha < 1:
        raise ValueError("alpha must be strictly between zero and one")
    raw_error = data.get("audit_error_upper", "0")
    if not isinstance(raw_error, str):
        raise ValueError("audit_error_upper must be an exact probability string")
    error = Fraction(raw_error)
    if not 0 <= error <= 1:
        raise ValueError("audit_error_upper must lie between zero and one")
    equal = inconclusive = 0
    for row in rows:
        if not isinstance(row, dict) or set(row) != {"left", "right"}:
            raise ValueError("each pair needs left and right histories")
        left, right = (None if row[key] is None else history_key(row[key]) for key in ("left", "right"))
        if left is None or right is None:
            inconclusive += 1
        elif left == right:
            equal += 1
    upper = paired_upper(n, n-equal, alpha)
    result = dict(planned_pairs=n, equal_complete_histories=equal, inconclusive_pairs=inconclusive,
                  unequal_or_inconclusive=n-equal, confidence_level=str(1-alpha),
                  advantage_confidence_upper=str(min(1, upper+error)))
    if "audit_error_upper" in data:
        result["audit_error_upper"] = str(error)
        result["binomial_upper"] = str(upper)
    return result


def examples():
    # Two equally likely public clock returns. In one law the addressed
    # readiness reply is correlated with that clock; in the other it is independent.
    def row(mass, clock, ready):
        return dict(mass=mass, rounds=[dict(signal=[], public=clock, private=[dict(owner=0, ready=ready)])])
    left = [row(1,0,False),row(1,1,True)]
    right = [row(1,c,v) for c in (0,1) for v in (False,True)]
    result = calculate(left,right)
    if (result["public_total"],result["private_total"],result["exact_advantage"]) != ("0","1/2","1/2"):
        raise AssertionError(result)
    # Branch mass imbalance can absorb all of a conditional discrepancy.
    # Within clock 0 the reads differ by conditional TV 2/3, but the
    # common mass survives the private probe in its entirety.
    unequal = calculate([row(1,0,False),row(2,0,True),row(1,1,True)],
                        [row(1,0,False),row(3,1,True)])
    if (unequal["public_total"], unequal["private_total"],
            unequal["conditional_product_upper_bound"]) != ("1/2","0","5/6"):
        raise AssertionError(unequal)
    stopped = calculate([dict(mass=1,rounds=[])],[row(2,0,False)])
    if stopped["public_total"] != "1" or stopped["private_total"] != "0":
        raise AssertionError(stopped)
    return dict(correlated_readiness=result, unequal_prefix_mass=unequal, stopped_before_round=stopped)


def unique(pairs):
    out = {}
    for key, value in pairs:
        if key in out:
            raise ValueError(f"duplicate object key {key}")
        out[key] = value
    return out


def reject_number(value):
    raise ValueError(f"use integers or exact string labels for observations: {value}")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    select = cli.add_mutually_exclusive_group(required=True)
    select.add_argument("--batch-audit", nargs=2, type=Path, metavar=("PLAN", "SAMPLES"),
                        help="bound complete-history advantage from ordered batches of unpaired captures")
    select.add_argument("--prefix-audit", nargs=2, type=Path, metavar=("PLAN", "SAMPLES"),
                        help="weight certified continuation overlap by separately measured prefix probabilities")
    select.add_argument("--atom-audit", nargs=2, type=Path, metavar=("PLAN", "SAMPLES"),
                        help="bound overlap from separate audits of predeclared or discovered exact histories")
    select.add_argument("--ticket-audit", nargs=2, type=Path, metavar=("PLAN", "SAMPLES"),
                        help="audit complete histories nominated by realized timing tickets")
    select.add_argument("--group-audit", nargs=2, type=Path, metavar=("PLAN", "SAMPLES"),
                        help="calibrate group probability with fixed or sequential arm audits")
    select.add_argument("--timing-capacities", type=Path, help="disjoint timing bands with mass floors and per-history caps")
    select.add_argument("--timing-bands", type=Path, help="exact or partial joint laws with compressed timestamps")
    select.add_argument("--pairs", type=Path, help="fixed-size audit of paired complete histories")
    select.add_argument("--laws", type=Path)
    select.add_argument("--intervals", type=Path, help="sharp bound from exhaustive or partial history intervals")
    select.add_argument("--examples", action="store_true")
    args = cli.parse_args()
    def read(path):
        return json.loads(path.read_text(), object_pairs_hook=unique, parse_float=reject_number, parse_constant=reject_number)

    if args.batch_audit:
        result = batch_audit(*(read(path) for path in args.batch_audit))
    elif args.prefix_audit:
        result = prefix_audit(*(read(path) for path in args.prefix_audit))
    elif args.atom_audit:
        result = atom_audit(*(read(path) for path in args.atom_audit))
    elif args.ticket_audit:
        result = ticket_audit(*(read(path) for path in args.ticket_audit))
    elif args.group_audit:
        result = group_audit(*(read(path) for path in args.group_audit))
    elif args.examples:
        result = examples()
    else:
        data = read(args.timing_capacities or args.timing_bands or args.pairs or args.intervals or args.laws)
        if args.timing_capacities:
            result = timing_capacities(data)
        elif args.timing_bands:
            result = timing_bands(data)
        elif args.pairs:
            result = paired_advantage(data)
        elif args.intervals:
            result = interval_advantage(data)
        elif not isinstance(data, dict) or set(data) != {"left", "right"}:
            raise ValueError("expected left and right laws")
        else:
            result = calculate(data["left"],data["right"])
    print(json.dumps(result, indent=2))
