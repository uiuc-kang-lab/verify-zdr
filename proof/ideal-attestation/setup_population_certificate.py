#!/usr/bin/env python3
"""Construct and independently replay exact finite setup-population certificates."""
import argparse
from collections import defaultdict
from fractions import Fraction
import json
from math import ceil, lcm
from pathlib import Path
import sys

from setup_population_certificate_data import canonical, digest, endpoint, load_json, mark, validate
from setup_population_certificate_replay import evaluate_witness, replay

__all__ = ["construct", "evaluate_witness", "load_json", "replay", "validate"]


def _transport(left, right, left_keys, right_keys):
    """Transport two positive occurrence maps. Consume at most one side per iteration."""
    lkeys, rkeys = iter(left_keys), iter(right_keys)
    i, j = next(lkeys, None), next(rkeys, None)
    while i is not None and j is not None:
        w = min(left[i], right[j])
        left[i] -= w
        right[j] -= w
        yield i, j, w
        if not left[i]:
            i = next(lkeys, None)
        if not right[j]:
            j = next(rkeys, None)


def _labels(table, weights, depth):
    groups = defaultdict(dict)
    for i, w in weights.items():
        groups[canonical(mark(table[i], depth))][i] = w
    return groups


def _public_edges(lgroups, rgroups):
    left = {a: sum(rows.values()) for a, rows in lgroups.items()}
    right = {a: sum(rows.values()) for a, rows in rgroups.items()}
    for a in sorted(left.keys() & right.keys()):
        w = min(left[a], right[a])
        left[a] -= w
        right[a] -= w
        yield a, a, w
    yield from _transport(left, right, sorted(a for a in left if left[a]),
                          sorted(a for a in right if right[a]))


def _terminal(left, right, lpar, rpar, strict):
    lkeys, rkeys = defaultdict(list), defaultdict(list)
    for i in lpar:
        lkeys[endpoint(left[i], strict)].append(i)
    for j in rpar:
        rkeys[endpoint(right[j], strict)].append(j)
    lrem, rrem = dict(lpar), dict(rpar)
    for key in sorted(lkeys.keys() & rkeys.keys()):
        yield from _transport(lrem, rrem, lkeys[key], rkeys[key])
    yield from _transport(lrem, rrem, sorted(i for i in lrem if lrem[i]),
                          sorted(j for j in rrem if rrem[j]))


def _split(rows, mass):
    ratio = mass / sum(rows.values())
    return {i: w * ratio for i, w in rows.items()}


def construct(population):
    """Build the local maximal witness. Return integer JSON after checking it independently."""
    validate(population)
    left, right = population["left"], population["right"]
    lroot = {i: Fraction(r["weight"]) for i,r in enumerate(left) if r["weight"]}
    rroot = {i: Fraction(r["weight"]) for i,r in enumerate(right) if r["weight"]}
    total = sum(row["weight"] for row in left)
    pending = [((), population["limit"] + 1, lroot, rroot)] if total else []
    nodes = []
    public = residual = Fraction(0)
    scale = 1
    while pending:
        path, remaining, lpar, rpar = pending.pop()
        node = {"path": list(path)}
        nodes.append(node)
        if not remaining:
            matrix = []
            node["matrix"] = matrix
            for i, j, w in _terminal(left, right, lpar, rpar, population["strict"]):
                matrix.append([i, j, w])
                scale = lcm(scale, w.denominator)
                if endpoint(left[i], population["strict"]) != endpoint(right[j], population["strict"]):
                    residual += w
            continue
        lgroups = _labels(left, lpar, len(path))
        rgroups = _labels(right, rpar, len(path))
        edges = []
        node["edges"] = edges
        for a, b, w in _public_edges(lgroups, rgroups):
            ls, rs = _split(lgroups[a], w), _split(rgroups[b], w)
            for portion in (ls, rs):
                for part in portion.values():
                    scale = lcm(scale, part.denominator)
            edge = {"left_mark": json.loads(a), "right_mark": json.loads(b),
                    "left": [[i, part] for i, part in ls.items()],
                    "right": [[i, part] for i, part in rs.items()]}
            index = len(edges)
            edges.append(edge)
            if a == b:
                stop = edge["left_mark"][0] == "end"
                pending.append((path+(index,), 0 if stop else remaining-1, ls, rs))
            else:
                public += w

    def refined(w):
        if scale % w.denominator:
            raise ArithmeticError("unexpected inexact population refinement")
        return w.numerator * (scale // w.denominator)

    for node in nodes:
        if "matrix" in node:
            for cell in node["matrix"]:
                cell[2] = refined(cell[2])
        else:
            for edge in node["edges"]:
                for alloc in (edge["left"], edge["right"]):
                    for entry in alloc:
                        entry[1] = refined(entry[1])
    q = 1 << population["suffix_bits"]
    report = dict(total_weight=total, scale=scale, refined_public=refined(public),
                  refined_residual=refined(residual), suffix_tickets=q,
                  budget=ceil((public+residual)*q), locally_maximal=True)
    certificate = dict(version=1, population_sha256=digest(population),
                       scale=scale, nodes=nodes, report=report)
    replay(population, certificate)
    return certificate


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    build = commands.add_parser("build", help="write a generated certificate to stdout")
    build.add_argument("population", type=Path)
    check = commands.add_parser("verify", help="independently verify an existing certificate")
    check.add_argument("population", type=Path)
    check.add_argument("certificate", type=Path)
    args = parser.parse_args(argv)
    try:
        population = load_json(args.population)
        result = construct(population) if args.command == "build" else replay(population, load_json(args.certificate))
        print(json.dumps(result, ensure_ascii=True, sort_keys=True, indent=2))
    except (OSError, ValueError) as error:
        parser.exit(1, f"{parser.prog}: {error}\n")


if __name__ == "__main__":
    main()
