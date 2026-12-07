"""Recompute mixed native and model prefix counts directly from each pinned byte table."""
from collections import Counter
from fractions import Fraction
import hashlib
import importlib.util
import json
import sys

END = None


def check(ok, message):
    if not ok:
        raise ValueError(message)


def read_module(label, path):
    spec = importlib.util.spec_from_file_location(label, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def observe(word, stop):
    h = ()
    for event in word:
        if stop(h) or (h and h[-1][0] == "terminal"):
            break
        h += (event,)
    return h, stop(h), bool(h and h[-1][0] == "terminal")


def populations(columns, weights):
    common, records = columns
    pre = tuple(("watched", v) for v in common)
    law = []
    for decision, tickets in zip((0x54, 0x11, "eof", "hold"), weights, strict=True):
        # The two lottery observations precede the host choice. The deterministic
        # strategy follows the visible directive on both arms; none is a hidden seed.
        group = "byte" if isinstance(decision, int) else "transport"
        h = pre + (("lottery-group", group), ("lottery-directive", decision))
        if decision != "hold":
            events, report = records[256 if decision == "eof" else decision]
            h += (("act", decision),) + tuple(("watched", v) for v in events) + (("terminal", tuple(report)),)
        law.append((h, tickets))
    return pre, law


def next_counts(rows, h):
    counts = Counter()
    for word, w in rows:
        check(type(w) is int and w >= 0, "invalid integral weight")
        if word[:len(h)] == h and w:
            counts[word[len(h)] if len(word) > len(h) else END] += w
    return counts


def exact(left, right, h, stop, tickets, factor, b):
    # Direct rational evaluation of the entire stopped population, independently
    # of the recursive reservation algorithm and its integer products.
    totals = next_counts(left, h).total(), next_counts(right, h).total()
    check(factor > 0 and 0 <= tickets <= min(totals) and factor * tickets == b * totals[0],
          "incompatible ticket units")
    paid = Counter()
    branches = 0

    def visit(path, incoming):
        nonlocal branches
        if not incoming:
            return
        l = next_counts(left, path)
        r = next_counts(right, path)
        check(incoming == b * l.total(), "incoming amount changed")
        if stop(path) or (path and path[-1][0] == "terminal"):
            paid[observe(path, stop)] += incoming
            return
        used = 0
        if len(l) > 1:
            branches += 1
        for edge, lc in l.items():
            rc = r[edge]
            check(lc * r.total() == rc * l.total(), "unequal conditional marginals")
            allocation = b * lc
            for parent, child in ((l.total(), lc), (r.total(), rc)):
                check(allocation * (factor * parent) == incoming * (factor * child), "wrong conditional fit")
            used += allocation
            if edge is END:
                paid[observe(path, stop)] += allocation
            else:
                visit(path + (edge,), allocation)
        check(used == incoming, "lost or duplicated tickets")

    visit(h, factor * tickets)
    for rows, mass in zip((left, right), totals, strict=True):
        direct = Counter()
        for word, w in rows:
            if w and word[:len(h)] == h:
                direct[observe(word, stop)] += Fraction(w, mass)
        normalized = {key: Fraction(value, factor * tickets) for key, value in paid.items()}
        check(normalized == direct, "stopped law disagrees with independent fractional replay")
    return paid, branches


def run(native, snow):
    h, l = populations(native, (1, 2, 1, 2))
    j, r = populations(snow, (2, 4, 2, 4))
    check(h == j and len(h) == 36, "changed prior fixture history")
    outside = (("other-public-history",),)
    left = [*l, (outside, 6), (outside + (("ignored",),), 0)]
    right = [*reversed(r), (outside, 0)]
    check(sum(w for _, w in left) == sum(w for _, w in right) == 12, "different original denominator")
    active = lambda _: False
    stop_bytes = lambda pre: bool(pre and pre[-1] == ("lottery-group", "byte"))
    paid, branch_count = exact(left, right, h, active, 1, 6, 1)
    early, _ = exact(left, right, h, stop_bytes, 1, 6, 1)
    stop_at_attach = lambda pre: pre == h
    attach, _ = exact(left, right, h, stop_at_attach, 1, 6, 1)
    check(attach == {(h, True, False): 6}, "did not stop at attachment")
    check(branch_count == 3 and paid.total() == early.total() == 6, "wrong branching topology")
    flags = lambda rows: [sum(v for (_, by, term), v in rows.items() if f(by, term))
                          for f in (lambda by, t: by, lambda by, t: t, lambda by, t: not by and not t)]
    check(flags(paid) == [0, 4, 2] and flags(early) == [3, 1, 2], "terminal/exhaustion distinction lost")
    check(paid[observe(l[0][0], active)] == 1, "wrong authentic row weight")
    # Independent rescaling of the represented entire laws to the same root ticket unit.
    normal_l = [(word, 2*w) for word, w in l]
    at_root, _ = exact(normal_l, right, (), active, 12, 1, 1)
    check(at_root.total() == 12 and flags(at_root) == [0, 8, 4], "wrong normalized root")
    # A full one-ticket allocation cannot realize either half. At factor two,
    # root edges are exact but the deeper 1:2 split is still indivisible.
    capacities = [sum((m * c) // 6 for c in (3, 3)) for m in (1, 2)]
    check(capacities == [0, 2] and sum(m // 3 for m in (1, 2)) == 0, "rounded partial layer")
    # Nonmatching one-step laws: residual 2/3 from differing marginals, plus 4/3 caused by integer floors.
    rows = [(2, 1), (1, 2)]
    d, m = 9, 2
    raw = [min(m*a*3, m*b*3) for a,b in rows]
    floors = [value//d for value in raw]
    discrepancy = Fraction(m*d-sum(raw),d)
    rounding = Fraction(sum(raw)-d*sum(floors),d)
    check((discrepancy, rounding, m-sum(floors)) == (Fraction(2,3), Fraction(4,3), 2), "bad unequal-law costs")
    for a in range(1, 7):
        for b in range(1, 7):
            for amount in range(5):
                for ac in range(a+1):
                    for bc in range(b+1):
                        ideal = min(Fraction(amount*ac,a), Fraction(amount*bc,b))
                        best = max(q for q in range(amount+1) if q*a<=amount*ac and q*b<=amount*bc)
                        check(best <= ideal < best+1 and best == min(amount*ac*b, amount*bc*a)//(a*b),
                              "not the maximal feasible integer allocation")
    mismatched = [*right[:-1], (outside, 0), (r[0][0], 1)]
    try:
        exact(left, mismatched, h, active, 1, 6, 1)
    except ValueError as error:
        check(str(error) == "unequal conditional marginals", str(error))
    else:
        raise ValueError("accepted different next probabilities")
    return {"prior_events": len(h), "original_denominator":12, "attachment_masses":[6,12],
            "incoming":1, "refinement":6, "refined_denominator":72, "refined_incoming":6,
            "refined_authentic_accepts":1, "conditional_authentic_probability":"1/6",
            "whole_experiment_authentic_share":"1/72", "mixed_nodes":branch_count,
            "never_stop_rule_terminal_exhausted":flags(paid), "early_stop_rule_terminal_exhausted":flags(early),
            "half_half_unscaled_capacities":capacities, "equalized_root_weight":at_root.total(),
            "equalized_root_unscaled_credit":12, "unequal_numerator_costs_over_nine":[6,12,18]}


def fixtures(root, record):
    name = "proof/final-byte-choice-coupling/evidence.json"
    source = root / name
    check(hashlib.sha256(source.read_bytes()).hexdigest() == record["parents_sha256"][name], "changed choice parent")
    choice = json.loads(source.read_bytes())
    for path, digest in choice["inputs_sha256"].items():
        check(hashlib.sha256((root/path).read_bytes()).hexdigest() == digest, "changed fixture reader")
    sys.path.insert(0,str(source.parent))
    reader = read_module("branching_choice_fixture", source.with_name("check.py"))
    parents = reader.read_parents(root)
    native, _ = reader.reader(root,reader.NATIVE,parents[reader.NATIVE])
    snow, _ = reader.reader(root,reader.SNOW,parents[reader.SNOW])
    reference = reader.build_arm(parents[reader.SNOW]["common_watched_word"],snow(parents[reader.SNOW]))
    check(reader.digest(reader.encoded(reference)) == record["comparison_arms_sha256"]["snow"], "different Snow rows")
    result = {}
    for cpu, digest in record["comparison_arms_sha256"]["native"].items():
        actual = reader.build_arm(parents[reader.BASE]["profiles"][cpu]["cut"]["watched_word"],native(parents[reader.NATIVE],cpu))
        check(reader.digest(reader.encoded(actual)) == digest, "different native columns")
        result[cpu] = run(actual,reference)
    check(set(result)=={"max","cortex-a53"} and result["max"]==result["cortex-a53"], "changed CPU profiles")
    return result
