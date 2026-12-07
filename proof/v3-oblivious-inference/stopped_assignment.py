"""Optimize a partial assignment over supplied audited pairs of stopped trials."""
import argparse
import json
from pathlib import Path

from occupancy_bounds import probability, transportation


def event_floors(entry, key):
    mapping = entry.get(key, {})
    if not isinstance(mapping, dict):
        raise ValueError(f"{key} must map event names to probabilities")
    return {name: probability(value) for name, value in mapping.items()}


def capacities(floors):
    if not isinstance(floors, dict):
        raise ValueError("expected a mapping of disjoint trial or group names to floors")
    atoms = {}
    total = 0
    for name, entry in floors.items():
        if isinstance(entry, dict):
            kinds = set(entry) - {'mass_floor'}
            if 'mass_floor' not in entry or not kinds or kinds - {'conditional_floors', 'marginal_floors'}:
                raise ValueError("group needs mass_floor and conditional_floors or marginal_floors")
            mass = probability(entry['mass_floor'])
            conditional = event_floors(entry, 'conditional_floors')
            marginal = event_floors(entry, 'marginal_floors')
            if sum(conditional.values()) > 1:
                raise ValueError("conditional trial floors exceed one")
            joint = {}
            for trial in dict.fromkeys([*conditional, *marginal]):
                joint[trial] = max(mass * conditional.get(trial, 0),
                                   mass + marginal.get(trial, 0) - 1)
                atoms[name, trial] = joint[trial]
            # For disjoint intersections, credit above this group's floor is
            # inconsistent: any binding marginal term grows at unit slope
            # with the true group mass, and the other floors cannot decrease.
            if sum(joint.values()) > mass:
                raise ValueError("incompatible floors for disjoint group outcomes")
        else:
            mass = probability(entry)
            atoms[name] = mass
        total += mass
    if total > 1:
        raise ValueError("trial or group mass floors exceed one")
    weights = list(atoms.values())
    return list(atoms), weights + [1-sum(weights)]


def trial_name(value):
    if isinstance(value, str):
        return value
    if isinstance(value, (list, tuple)) and len(value) == 2 and all(isinstance(k, str) for k in value):
        return tuple(value)
    raise ValueError("expected a trial name or a [group, trial] pair")


def evaluate(left, right, audited_pairs):
    left_names, supply = capacities(left)
    right_names, demand = capacities(right)
    li = {name: i for i, name in enumerate(left_names)}
    ri = {name: i for i, name in enumerate(right_names)}
    reward = [[0 for _ in demand] for _ in supply]
    for pair in audited_pairs:
        if not isinstance(pair, (list, tuple)) or len(pair) != 2:
            raise ValueError("an audited pair needs two trial names")
        a, b = map(trial_name, pair)
        if a not in li or b not in ri:
            raise ValueError("audited pair names an unknown trial")
        reward[li[a]][ri[b]] = 1

    # Only named audited pairs earn credit. The final row and column let the
    # optimizer dispose of unknown mass without assuming anything about it.
    plan, u, v = transportation(supply, demand, reward)
    if [sum(row) for row in plan] != supply or [sum(col) for col in zip(*plan)] != demand:
        raise ArithmeticError("transport plan violates marginal capacities")
    credit = 0
    matched = []
    for i, row in enumerate(plan):
        for j, mass in enumerate(row):
            if mass < 0 or u[i] + v[j] < reward[i][j]:
                raise ArithmeticError("invalid transport certificate")
            if mass and reward[i][j]:
                matched.append([left_names[i], right_names[j], str(mass)])
                credit += mass
    dual = sum(a*b for a, b in zip(supply, u)) + sum(a*b for a, b in zip(demand, v))
    if dual != credit:
        raise ArithmeticError("assignment did not attain its certified upper limit")
    return {'assignment': matched, 'matched_mass': str(credit),
            'stopped_advantage_upper': str(1-credit)}


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('certificate', type=Path)
    args = cli.parse_args()
    try:
        print(json.dumps(evaluate(**json.loads(args.certificate.read_text()))))
    except (OSError, ValueError, TypeError) as exc:
        cli.exit(1, str(exc) + '\n')
