#!/usr/bin/env python3
"""Bound the signed CryptoVerif runtime aliases for supplied query caps and operation costs."""
import argparse
import ast
from collections import Counter
from fractions import Fraction
from functools import cache
import json
from math import prod
from pathlib import Path
import re

import packet_advantage_inputs as risk

COUNTS = risk.COUNTS
SCHEMA = 'fv-zdr-packet-runtime-v1'


def split(text, separator):
    """Split a displayed CryptoVerif expression only at depth zero."""
    depth = start = 0
    parts = []
    for i, ch in enumerate(text):
        if ch == '(':
            depth += 1
        elif ch == ')':
            depth -= 1
        elif depth == 0 and text.startswith(separator, i):
            parts.append(text[start:i])
            start = i + len(separator)
        if depth < 0:
            raise ValueError('unbalanced closing parenthesis')
    if depth:
        raise ValueError('unbalanced opening parenthesis')
    return [*parts, text[start:]]


@cache
def coefficient(source):
    rewritten = risk.resources.RESOURCE.sub(lambda m: 'v' + str(COUNTS.index(m[0])), source)
    if not re.fullmatch(r'[v0-9 ()+*^-]+', rewritten):
        raise ValueError('unexpected resource coefficient ' + source)
    tree = ast.parse(rewritten.replace('^', '**'), mode='eval').body

    def expand(node):
        if isinstance(node, ast.Constant) and type(node.value) is int and node.value >= 0:
            return {(): node.value}
        if isinstance(node, ast.Name) and re.fullmatch(r'v[0-9]+', node.id):
            index = int(node.id[1:])
            if index < len(COUNTS):
                return {(index,): 1}
        if isinstance(node, ast.BinOp):
            a, b = expand(node.left), expand(node.right)
            result = Counter()
            if (isinstance(node.op, ast.Pow) and isinstance(node.left, ast.Name)
                    and isinstance(node.right, ast.Constant) and node.right.value == 2):
                key, = a
                return {key + key: 1}
            if isinstance(node.op, ast.Mult):
                for key, amount in a.items():
                    for other, scale in b.items():
                        result[tuple(sorted(key + other))] += amount * scale
            elif isinstance(node.op, (ast.Add, ast.Sub)):
                result.update(a)
                if isinstance(node.op, ast.Add):
                    result.update(b)
                else:
                    result.subtract(b)
            else:
                raise ValueError('unsupported arithmetic in ' + source)
            return result
        raise ValueError('unsupported resource syntax in ' + source)

    terms = {key: value for key, value in expand(tree).items() if value}
    if any(key and value < 0 for key, value in terms.items()):
        raise ValueError('non-monotone or unsupported resource polynomial ' + source)
    return terms


@cache
def price_tree(source):
    """Keep time(operation, exact symbolic sizes) opaque, including its game number."""
    terms = split(source, ' + ')
    if len(terms) > 1:
        return ('sum', tuple(price_tree(term) for term in terms))
    if source.startswith('max(') and source.endswith(')'):
        branches = split(source[4:-1], ', ')
        if len(branches) != 2:
            raise ValueError('expected two branches of max')
        return ('max', tuple(price_tree(branch) for branch in branches))
    if source.startswith('n_M * '):
        return ('messages', (price_tree(source[len('n_M * '):]),))
    if source == 'time' or (re.fullmatch(r'time\(.+\)', source) and len(split(source, ' * ')) == 1):
        return ('atom', source)
    raise ValueError('unexpected operation-time expression ' + source)


def parse_alias(expression):
    # CryptoVerif sometimes prints two equal presentations of the same alias.
    # The expanded RHS already includes the adversary time in that case.
    expression = re.sub(r'^time \+ time\(game [0-9]+\) = (?=time \+ )', '', expression)
    result = []
    for summand in split(expression, ' + '):
        factors = split(summand, ' * ')
        if len(factors) == 1:
            factors.insert(0, '1')
        counts, operation = ' * '.join(factors[:-1]), factors[-1]
        coefficient(counts)
        result.append((counts, price_tree(operation)))
    return result


def polynomial_value(source, counts):
    return sum(factor * prod(counts[i] for i in key) for key, factor in coefficient(source).items())


def atoms(tree):
    kind, body = tree
    if kind == 'atom':
        yield body
    else:
        for item in body:
            yield from atoms(item)


def cost_range(tree, costs, messages):
    kind, body = tree
    if kind == 'atom':
        return costs[body]
    bounds = [cost_range(item, costs, messages) for item in body]
    if kind == 'messages':
        return tuple(messages * value for value in bounds[0])
    operation = max if kind == 'max' else sum
    return tuple(operation(values) for values in zip(*bounds))


def domain(epochs, attempts, commands):
    packet = risk.resources.underlying()
    report = risk.resources.specialize(epochs, attempts, commands)
    aliases = {name: parse_alias(expr) for name, expr in packet['time_aliases'].items()}
    counts = report['replication'] | {'#'+key: val for key, val in report['driver_query_caps'].items()}
    document = {'schema': SCHEMA, 'game_sha256': packet['game_sha256'], 'budget': report['budget'],
                'outer_resource_caps': counts, 'time_aliases_sha256': risk.digest(packet['time_aliases']),
                'bit_secrecy_sha256': risk.resources.sha(packet['bit_secrecy'].encode())}
    return document, aliases


def template(epochs, attempts, commands, operation_upper=None, adversary_upper=None):
    document, aliases = domain(epochs, attempts, commands)
    names = {name for alias in aliases.values() for _, tree in alias for name in atoms(tree)}
    for upper in (operation_upper, adversary_upper):
        if upper is not None:
            risk.ratio(upper)
    costs = {name: {'lower': '0', 'upper': adversary_upper if name == 'time' else operation_upper}
             for name in sorted(names)}
    return {'domain': document, 'operation_cost': costs}


def evaluate(document):
    if not isinstance(document, dict) or set(document) != {'domain', 'operation_cost'}:
        raise ValueError('expected domain and operation_cost')
    try:
        budget = document['domain']['budget']
        expected, aliases = domain(budget['epochs'], budget['attempts'], budget['public_commands'])
    except (KeyError, TypeError) as exc:
        raise ValueError('missing packet budget') from exc
    if risk.digest(document['domain']) != risk.digest(expected):
        raise ValueError('different signed packet game, alias definitions or resource caps')
    names = {name for alias in aliases.values() for _, tree in alias for name in atoms(tree)}
    supplied = document['operation_cost']
    if not isinstance(supplied, dict) or set(supplied) != names:
        raise ValueError('operation cost domain changed')
    costs = {}
    for name, limits in supplied.items():
        if not isinstance(limits, dict) or set(limits) != {'lower', 'upper'}:
            raise ValueError('expected lower and upper costs for ' + name)
        low, high = risk.ratio(limits['lower']), risk.ratio(limits['upper'])
        if low > high:
            raise ValueError('inverted cost interval for ' + name)
        costs[name] = low, high
    counts = [expected['outer_resource_caps'][name] for name in COUNTS]
    upper = {}
    for name, terms in aliases.items():
        total = Fraction()
        for polynomial, tree in terms:
            cap = polynomial_value(polynomial, counts)
            low, high = cost_range(tree, costs, expected['outer_resource_caps']['n_M'])
            total += cap * (low if cap < 0 else high)
        upper[name] = str(max(0, total))
    return {'domain_sha256': risk.digest(expected), 'assumptions_sha256': risk.digest(document),
            'runtime_upper': upper,
            'scope': 'All supplied cost intervals, including adversary time, must hold jointly on the stated resource domain.'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest='mode', required=True)
    prep = modes.add_parser('template')
    prep.add_argument('--epochs', type=int, required=True)
    prep.add_argument('--attempts', type=int, required=True)
    prep.add_argument('--commands', type=int)
    prep.add_argument('--operation-upper', help='apply one supplied upper bound to every operation at every listed size')
    prep.add_argument('--adversary-upper', help='supplied upper bound on the complete adversary runtime')
    run = modes.add_parser('evaluate')
    run.add_argument('assumptions', type=Path)
    args = parser.parse_args()
    try:
        if args.mode == 'template':
            result = template(args.epochs, args.attempts, args.commands, args.operation_upper, args.adversary_upper)
        else:
            result = evaluate(json.loads(args.assumptions.read_bytes()))
    except (ValueError, OSError) as error:
        parser.exit(1, str(error)+'\n')
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
