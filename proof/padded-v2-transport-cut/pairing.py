"""Construct and check an optimal finite coupling for supported complete replies."""
from collections import defaultdict, deque
from math import lcm


def problem(left, right, support):
    for arm in (left, right):
        for reply, state, weight in arm:
            if ((reply is not None and not isinstance(reply, str)) or (not isinstance(state, str) and not (state is None and reply is None))
                    or type(weight) is not int or weight < 0):
                raise ValueError("invalid original conditional row")
    if not isinstance(support, (set, frozenset)) or any(
            not isinstance(key, tuple) or len(key) != 3 or not all(isinstance(x, str) for x in key)
            for key in support):
        raise ValueError("expected support triples of complete reply and successor states")
    totals = [sum(w for _, _, w in arm) for arm in (left, right)]
    if not all(totals):
        raise ValueError("both original arm totals must be positive")
    width = lcm(*totals)
    supply, demand = [[w * (width // total) for _, _, w in arm]
                      for arm, total in zip((left, right), totals)]
    return width, supply, demand


def good(left, right, support, i, j):
    reply, state, _ = left[i]
    other, successor, _ = right[j]
    return reply is not None and reply == other and (reply, state, successor) in support


def good_edges(left, right, support):
    targets = defaultdict(list)
    for j, (reply, state, _) in enumerate(right):
        targets[reply, state].append(j)
    allowed = defaultdict(list)
    for reply, state, successor in sorted(support):
        allowed[reply, state].extend(targets.get((reply, successor), ()))
    for i, (reply, state, _) in enumerate(left):
        for j in allowed.get((reply, state), ()):
            yield i, j


def indices(values, size):
    if type(values) is not list or any(type(x) is not int or not 0 <= x < size for x in values):
        raise ValueError("invalid cut index")
    selected = set(values)
    if len(selected) != len(values):
        raise ValueError("repeated cut index")
    return selected


def crosses_cut(left, right, support, left_cut, right_cut):
    # A duplicate class may be split in an otherwise valid original cut.
    # Detect any selected source occurrence and any unselected target.
    from_classes = {(left[i][0], left[i][1]) for i in left_cut}
    to_classes = {(reply, state) for j, (reply, state, _) in enumerate(right) if j not in right_cut}
    return any((reply, state) in from_classes and (reply, successor) in to_classes
               for reply, state, successor in support)


def verify(left, right, support, cert):
    width, supply, demand = problem(left, right, support)
    if type(cert) is not dict or cert.keys() != {"width", "pairs", "left_cut", "right_cut", "retained"}:
        raise ValueError("invalid coupling certificate fields")
    if type(cert["width"]) is not int or cert["width"] != width or type(cert["retained"]) is not int:
        raise ValueError("incorrect coupling scale or retained weight")
    left_cut = indices(cert["left_cut"], len(left))
    right_cut = indices(cert["right_cut"], len(right))
    if crosses_cut(left, right, support, left_cut, right_cut):
        raise ValueError("certificate cut crosses a supported pair")
    cut = sum(w for i, w in enumerate(supply) if i not in left_cut) + sum(demand[j] for j in right_cut)
    retained = 0
    seen = set()
    if type(cert["pairs"]) is not list:
        raise ValueError("expected a sparse coupling")
    for row in cert["pairs"]:
        if not isinstance(row, (list, tuple)) or len(row) != 3 or any(type(x) is not int for x in row):
            raise ValueError("invalid coupling entry")
        i, j, w = row
        if not (0 <= i < len(left) and 0 <= j < len(right) and w > 0) or (i, j) in seen:
            raise ValueError("invalid or duplicate original occurrence pair")
        seen.add((i, j))
        supply[i] -= w
        demand[j] -= w
        if good(left, right, support, i, j):
            retained += w
    if any(supply) or any(demand):
        raise ValueError("coupling changes original occurrence marginals")
    if retained != cut or cert["retained"] != retained:
        raise ValueError("retained weight does not attain the certified cut")
    return retained


def classes(rows, capacities):
    groups = {}
    for i, (reply, state, _) in enumerate(rows):
        groups.setdefault((reply, state), []).append(i)
    grouped = [(reply, state, sum(capacities[i] for i in occurrences))
               for (reply, state), occurrences in groups.items()]
    return grouped, list(groups.values())


def good_class_flow(left, right, support, width):
    offset = len(left)
    source = offset + len(right)
    sink = source + 1
    residual = [dict() for _ in range(sink + 1)]

    def edge(a, b, capacity):
        residual[a][b] = capacity
        residual[b][a] = 0

    for i, (_, _, w) in enumerate(left):
        edge(source, i, w)
    for j, (_, _, w) in enumerate(right):
        edge(offset + j, sink, w)
    for i, j in good_edges(left, right, support):
        edge(i, offset + j, width + 1)

    # Shortest augmenting paths can undo an earlier assignment through a
    # reverse edge. Each augmentation sends the whole bottleneck at once.
    while True:
        parent = {source: source}
        queue = deque([source])
        while queue and sink not in parent:
            a = queue.popleft()
            for b, capacity in residual[a].items():
                if capacity and b not in parent:
                    parent[b] = a
                    queue.append(b)
        if sink not in parent:
            break
        amount = width
        b = sink
        while b != source:
            a = parent[b]
            amount = min(amount, residual[a][b])
            b = a
        b = sink
        while b != source:
            a = parent[b]
            residual[a][b] -= amount
            residual[b][a] += amount
            b = a

    pairs = {(i, j): residual[offset + j][i] for i, j in good_edges(left, right, support)
             if residual[offset + j][i]}
    return pairs, {i for i in range(offset) if i in parent}, {j for j in range(len(right)) if offset + j in parent}


def lift_good_flow(class_pairs, left_groups, right_groups, supply, demand):
    left_remaining = [deque(i for i in group if supply[i]) for group in left_groups]
    right_remaining = [deque(j for j in group if demand[j]) for group in right_groups]
    pairs = {}
    for (left_class, right_class), weight in class_pairs.items():
        left_queue = left_remaining[left_class]
        right_queue = right_remaining[right_class]
        while weight:
            i, j = left_queue[0], right_queue[0]
            part = min(weight, supply[i], demand[j])
            pairs[i, j] = part
            weight -= part
            supply[i] -= part
            demand[j] -= part
            if supply[i] == 0:
                left_queue.popleft()
            if demand[j] == 0:
                right_queue.popleft()
    return pairs


def solve(left, right, support):
    width, supply, demand = problem(left, right, support)
    left_classes, left_groups = classes(left, supply)
    right_classes, right_groups = classes(right, demand)
    class_pairs, left_cut, right_cut = good_class_flow(left_classes, right_classes, support, width)
    pairs = lift_good_flow(class_pairs, left_groups, right_groups, supply, demand)
    retained = sum(class_pairs.values())
    # Complete the two original marginals, retaining the actual stopped
    # and unsupported occurrences on each side.
    j = 0
    for i, remaining in enumerate(supply):
        while remaining:
            while demand[j] == 0:
                j += 1
            w = min(remaining, demand[j])
            pairs[i, j] = pairs.get((i, j), 0) + w
            remaining -= w
            demand[j] -= w
    cert = {"width": width, "pairs": [[i, j, w] for (i, j), w in sorted(pairs.items())],
            "retained": retained, "left_cut": sorted(i for group in left_cut for i in left_groups[group]),
            "right_cut": sorted(j for group in right_cut for j in right_groups[group])}
    verify(left, right, support, cert)
    return cert
