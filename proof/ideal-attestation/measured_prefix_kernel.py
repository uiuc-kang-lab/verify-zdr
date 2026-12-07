"""Evaluate the finite measured Prefix from measured_application_endpoints.rs.

Evaluation needs the exact common initial weights, joint transition counts and
history-only decisions on positive support, including after divergence. Supplying
estimated frequencies does not establish that a deployed device has these laws.
All masses use the original unit of the input starts, times width**steps.

The version-1 document has width, steps, starts, policy, kernel, gate and an
optional extract. The tables use JSON values directly, without stringified keys.

* starts: [{state, history: [...], weight}]
* policy: [{history, action}] or [{history, stop: true}]. JSON null is a valid
  action. The scheduler is consulted only while a step remains.
* kernel: [{state, action, outcomes: [{left: {state, event},
  right: {state, event}, weight}]}]. Each supplied law sums to width.
  Left is the device column; right is the reference column.
* gate: [{history, handoff: boolean}], consulted at positive endpoints.
* extract: {left: [{state, history, residual}], right: [...]}. A residual has
  snapshot, challenger and words (an array of u64). Each arm may extract
  different retained state from the same mathematical endpoint.

project=None derives endpoint projections when matched_open is positive.
project=False gives counts and raw endpoints. project=True forces projection.
strict may be a boolean or a mapping from each arm to a boolean. A scoped
closed endpoint uses a canonical ignored residual in the rendered population
row; it asserts no physical snapshot, challenger value or remaining words.
"""
import argparse
from collections import Counter
import json

from setup_population_certificate_data import array, canonical, exact_json, fields, load_json, natural


ARMS = ("left", "right")


def _history(value, where):
    return tuple(canonical(x) for x in array(value, where))


def _decode_history(key):
    return [json.loads(x) for x in key]


def _endpoint(row, where):
    return canonical(row["state"]), _history(row["history"], where + ".history")


def _boolean(value, where):
    if type(value) is not bool:
        raise ValueError(where + " must be a boolean")
    return value


def _strict_modes(value):
    if type(value) is bool:
        return dict.fromkeys(ARMS, value)
    fields(value, ARMS, "strict")
    return {arm: _boolean(value[arm], "strict." + arm) for arm in ARMS}


def _insert(table, key, value, where):
    if key in table:
        raise ValueError("duplicate function entry in " + where)
    table[key] = value


def _lookup(table, key, where):
    if key not in table:
        raise ValueError("missing " + where + " on positive support")
    return table[key]


def _residual(value, where):
    fields(value, ("snapshot", "challenger", "words"), where)
    for word in array(value["words"], where + ".words"):
        if natural(word, where + ".words") >= 1 << 64:
            raise ValueError(where + ".words contains a value outside u64")
    return canonical(value)


def _masked():
    return {"snapshot": None, "challenger": None, "words": []}


def _tables(model):
    keys = ("version", "width", "steps", "starts", "policy", "kernel", "gate")
    fields(model, (*keys, "extract") if type(model) is dict and "extract" in model else keys, "prefix")
    exact_json(model)
    if natural(model["version"], "prefix.version") != 1:
        raise ValueError("unsupported measured prefix version")
    width = natural(model["width"], "width")
    steps = natural(model["steps"], "steps")
    starts = Counter()
    for row in array(model["starts"], "starts"):
        fields(row, ("state", "history", "weight"), "start")
        point = _endpoint(row, "start")
        w = natural(row["weight"], "start.weight")
        if w:
            starts[point] += w
    policy, kernel, gates = {}, {}, {}
    for row in array(model["policy"], "policy"):
        if type(row) is dict and "stop" in row:
            fields(row, ("history", "stop"), "policy stop")
            if row["stop"] is not True:
                raise ValueError("policy stop must be true")
            action = None
        else:
            fields(row, ("history", "action"), "policy action")
            action = canonical(row["action"])
        _insert(policy, _history(row["history"], "policy.history"), action, "policy")
    for row in array(model["kernel"], "kernel"):
        fields(row, ("state", "action", "outcomes"), "kernel row")
        edges = Counter()
        for edge in array(row["outcomes"], "kernel outcomes"):
            fields(edge, ("left", "right", "weight"), "joint outcome")
            endpoints = []
            for arm in ARMS:
                output = edge[arm]
                fields(output, ("state", "event"), "column outcome")
                endpoints.append((canonical(output["state"]), canonical(output["event"])))
            weight = natural(edge["weight"], "joint outcome weight")
            if weight:
                edges[tuple(endpoints)] += weight
        if sum(edges.values()) != width:
            raise ValueError("kernel outcome weight does not equal width")
        _insert(kernel, (canonical(row["state"]), canonical(row["action"])), edges, "kernel")
    for row in array(model["gate"], "gate"):
        fields(row, ("history", "handoff"), "gate row")
        _insert(gates, _history(row["history"], "gate.history"), _boolean(row["handoff"], "gate.handoff"), "gate")
    extracts = {arm: {} for arm in ARMS}
    if "extract" in model:
        fields(model["extract"], ARMS, "extract")
        for arm in ARMS:
            for row in array(model["extract"][arm], "extract." + arm):
                fields(row, ("state", "history", "residual"), "extract row")
                _insert(extracts[arm], _endpoint(row, "extract"), _residual(row["residual"], "extract.residual"),
                        "extract." + arm)
    return width, steps, starts, policy, kernel, gates, extracts


def _walk(starts, width, steps, policy, kernel, column):
    """column=None counts the common tree and its first mismatches."""
    frontier = starts
    leaves = Counter()
    first = Counter()
    for remaining in range(steps, 0, -1):
        if not frontier:
            break
        children = Counter()
        # Multiplicity of unused tickets applies at stop or first mismatch.
        # Compute it only when a branch actually terminates this way.
        tail = None
        for (state, history), origin in frontier.items():
            action = _lookup(policy, history, "policy decision")
            if action is None:
                if tail is None:
                    tail = width ** (remaining - 1)
                leaves[state, history] += origin * width * tail
                continue
            edges = _lookup(kernel, (state, action), "joint kernel row")
            for (left, right), count in edges.items():
                if column is None and left != right:
                    if tail is None:
                        tail = width ** (remaining - 1)
                    reason = "protected_only" if left[1] == right[1] else "public"
                    first[steps - remaining + 1, reason] += origin * count * tail
                else:
                    successor, event = right if column == "right" else left
                    children[successor, history + (event,)] += origin * count
        frontier = children
    leaves.update(frontier)
    return leaves, first


def _raw_rows(points):
    return [{"state": json.loads(s), "history": _decode_history(h), "weight": mass}
            for (s, h), mass in sorted(points.items())]


def _project(points, gates, extracts, strict, arm):
    counts = Counter()
    ignored = canonical(_masked())
    for point, mass in points.items():
        history = point[1]
        opened = gates[history]
        residual = _lookup(extracts, point, "extract." + arm) if strict or opened else ignored
        counts[history, opened, residual] += mass
    return [{"history": _decode_history(h), "handoff": gate, "residual": json.loads(residual), "weight": mass}
            for (h, gate, residual), mass in sorted(counts.items())]


def evaluate(measurement, *, strict=True, project=None):
    """Derive original masses, actual endpoints, common leaves and projected measures."""
    modes = _strict_modes(strict)
    if project is not None:
        _boolean(project, "project")
    width, steps, starts, policy, kernel, gates, extracts = _tables(measurement)
    total = sum(starts.values()) * width ** steps if starts else 0
    # Empty experiment: no positive ticket ever requests a decision, residual
    # or transition. At depth zero, 0**0 is one and the starts are endpoints.
    live = starts if total else Counter()
    actual = {arm: _walk(live, width, steps, policy, kernel, arm)[0] for arm in ARMS}
    common, first = _walk(live, width, steps, policy, kernel, None)
    for points in actual.values():
        for _, h in points:
            _lookup(gates, h, "endpoint gate")
        if sum(points.values()) != total or any(points[p] < n for p, n in common.items()):
            raise RuntimeError("prefix marginal failed mass conservation")
    matched_open = sum(mass for (_, h), mass in common.items() if gates[h])
    matched_closed = sum(common.values()) - matched_open
    reasons = {reason: sum(w for (_, r), w in first.items() if r == reason)
               for reason in ("protected_only", "public")}
    bad = sum(reasons.values())
    if matched_open + matched_closed + bad != total:
        raise RuntimeError("common prefix failed first-mismatch partition")
    projected = None
    if project is True or (project is None and matched_open):
        projected = {arm: _project(actual[arm], gates, extracts[arm], modes[arm], arm) for arm in ARMS}
    return {"total": total, "matched_open": matched_open, "matched_closed": matched_closed, "bad": bad,
            "first_difference": reasons, "first_difference_by_step": [
                {"step": step, "cause": cause, "weight": w} for (step, cause), w in sorted(first.items())],
            "matched_endpoints": _raw_rows(common), "actual": {arm: _raw_rows(actual[arm]) for arm in ARMS},
            "strict": modes, "projected": projected}


def _count_projection(rows, strict):
    measure = Counter()
    for row in array(rows, "right population"):
        order = ("history", "handoff", "residual", "weight")
        fields(row, (*order, "attempts", "end") if type(row) is dict and "attempts" in row else order,
               "right population row")
        h = _history(row["history"], "right history")
        gate = _boolean(row["handoff"], "right handoff")
        residual = _residual(row["residual"], "right residual")
        weight = natural(row["weight"], "right weight")
        if weight:
            measure[h, gate, residual if strict or gate else None] += weight
    return measure


def verify_right(report, arm, certificate_rows, *, strict=True):
    """Compare a fresh evaluate() result against the original right-row measure.

    Certificate attempts/end metadata belongs to #310's separate population
    validator. Here the gate and the full required residual accompany history.
    Split or merged equal atoms are allowed. Weights must be in original units.
    """
    if arm not in ARMS:
        raise ValueError("arm must be left or right")
    _boolean(strict, "strict")
    if strict and not report["strict"][arm]:
        raise ValueError("strict comparison requires a strict measured projection")
    if report["projected"] is None:
        raise ValueError("endpoint projection was skipped")
    exact_json(certificate_rows)
    expected = _count_projection(report["projected"][arm], strict)
    given = _count_projection(certificate_rows, strict)
    if expected != given:
        raise ValueError("right population differs from the measured " + arm + " endpoint measure")
    return True


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Replay an exact finite measured prefix")
    parser.add_argument("measurement")
    parser.add_argument("--scoped", choices=ARMS, action="append", default=[])
    choice = parser.add_mutually_exclusive_group()
    choice.add_argument("--counts-only", action="store_true")
    choice.add_argument("--force-projection", action="store_true")
    args = parser.parse_args()
    mode = {arm: arm not in args.scoped for arm in ARMS}
    projection = False if args.counts_only else True if args.force_projection else None
    print(json.dumps(evaluate(load_json(args.measurement), strict=mode, project=projection), indent=2, sort_keys=True))
