#!/usr/bin/env python3
"""Inspect or evaluate the pinned packet secrecy expression with explicit assumptions."""
import argparse
import ast
from collections import Counter
from fractions import Fraction
import hashlib
import json
from math import lcm
from pathlib import Path
import re

import query_resources as resources


COUNTS = tuple(sorted({'#' + port for port in resources.PORTS} | {'n_C', 'n_S', 'n_M'}))
PRIMITIVES = ('P_encctxt', 'Pprf', 'P_hash', 'Pcoll1rand', 'Pcoll2rand', 'pPRF_ODH', 'P_enc')
RECIPROCAL = '1/|hashoutput_t|'
LEAF = re.compile(r'\b(' + '|'.join(PRIMITIVES) + r')\(|/\s*\|hashoutput_t\|')
SCHEMA = 'fv-zdr-packet-risk-v1'


def digest(value):
    raw = json.dumps(value, sort_keys=True, separators=(',', ':')).encode()
    return hashlib.sha256(raw).hexdigest()


def parse_outer(expression):
    """Keep primitive calls opaque, including their signed runtime and size arguments."""
    if re.search(r'\b(?:leaf|count)_[0-9]+', expression):
        raise ValueError('unexpected internal name in the packet expression')
    calls = []
    tokens = []
    at = 0
    while match := LEAF.search(expression, at):
        tokens.append(expression[at:match.start()])
        at = match.end()
        if match.group(1):
            open_parens = 1
            while open_parens and at < len(expression):
                open_parens += (expression[at] == '(') - (expression[at] == ')')
                at += 1
            if open_parens:
                raise ValueError('unfinished primitive application')
            call = expression[match.start():at]
        else:
            tokens.append('*')
            call = RECIPROCAL
        if call not in calls:
            calls.append(call)
        tokens.append('leaf_' + str(calls.index(call)))
    tokens.append(expression[at:])
    outer = ''.join(tokens)
    for index, name in enumerate(COUNTS):
        outer = re.sub(r'(?<!\w)' + re.escape(name) + r'(?!\w)', 'count_' + str(index), outer)
    # Parse the checked outer language only. No Python expression is executed.
    if not re.fullmatch(r'[a-z_0-9()*+ ^]+', outer):
        raise ValueError('unsupported symbol outside a primitive application')
    return calls, ast.parse(outer.replace('^', '**'), mode='eval').body


def terms_for(tree, calls):

    def expand(node):
        if isinstance(node, ast.Constant) and type(node.value) is int and node.value >= 0:
            return [(node.value, (), ())]
        if isinstance(node, ast.Name):
            name = node.id
            for prefix, values in (('count_', COUNTS), ('leaf_', calls)):
                if re.fullmatch(prefix + r'[0-9]+', name):
                    i = int(name[len(prefix):])
                    if i < len(values):
                        return [(1, (i,), ())] if prefix == 'count_' else [(1, (), (i,))]
        if isinstance(node, ast.BinOp):
            if isinstance(node.op, ast.Add):
                return expand(node.left) + expand(node.right)
            if isinstance(node.op, ast.Mult):
                return [(a*b, i+j, k+m) for a, i, k in expand(node.left) for b, j, m in expand(node.right)]
            if (isinstance(node.op, ast.Pow) and isinstance(node.left, ast.Name)
                    and node.left.id.startswith('count_') and isinstance(node.right, ast.Constant)
                    and type(node.right.value) is int and 0 <= node.right.value <= 2):
                coefficient, indices, leaves = expand(node.left)[0]
                return [(coefficient, indices * node.right.value, leaves)]
        raise ValueError('unsupported outer packet bound expression')

    terms = []
    for coefficient, counts, leaves in expand(tree):
        if len(leaves) != 1:
            raise ValueError('each term must multiply exactly one primitive bound or reciprocal')
        terms.append((coefficient, sorted(Counter(counts).items()), leaves[0]))
    return terms


def flatten(expression):
    calls, tree = parse_outer(expression)
    return calls, terms_for(tree, calls)


def scope(epochs, attempts, commands):
    packet = resources.underlying()
    report = resources.specialize(epochs, attempts, commands)
    calls, terms = flatten(packet['bit_secrecy'])
    counts = report['replication'] | {'#'+name: cap for name, cap in report['driver_query_caps'].items()}
    aliases = {**{'#'+key: 'q_'+ctor for key, (ctor, _) in resources.PORTS.items()},
               **{key:str(value) for key, value in report['replication'].items()}}
    specialized = [resources.RESOURCE.sub(lambda m: aliases[m[0]], call) for call in calls]
    domain = {
        'schema': SCHEMA, 'receipt_sha256': resources.RECEIPT_SHA, 'game_sha256': packet['game_sha256'],
        'budget': report['budget'], 'outer_resource_caps': counts,
        'query_domains': report['finite_maximum_over_integer_query_bounds'],
        'primitive_calls': specialized, 'time_aliases': report['time_aliases'],
        'bit_secrecy': report['bit_secrecy'],
    }
    return domain, calls, terms


def template(epochs, attempts, commands):
    domain, _, _ = scope(epochs, attempts, commands)
    return {'domain': domain, 'primitive_upper': dict.fromkeys(PRIMITIVES),
            'hashoutput_cardinality_lower': None}


def ratio(value):
    if not isinstance(value, str) or not re.fullmatch(r'(?:0|[1-9][0-9]*)(?:/[1-9][0-9]*)?', value):
        raise ValueError('expected a nonnegative integer or fraction written as a string')
    return Fraction(value)


def evaluate(document, weight):
    if type(weight) is not int or weight <= 0:
        raise ValueError('the finite experiment must have positive weight')
    if not isinstance(document, dict) or set(document) != {'domain', 'primitive_upper', 'hashoutput_cardinality_lower'}:
        raise ValueError('expected a packet risk template')
    try:
        budget = document['domain']['budget']
        domain, calls, terms = scope(budget['epochs'], budget['attempts'], budget['public_commands'])
    except (KeyError, TypeError) as e:
        raise ValueError('invalid packet resource budget') from e
    if digest(document['domain']) != digest(domain):
        raise ValueError('resource domain, primitive calls or time aliases differ from the checked game')
    upper = document['primitive_upper']
    if not isinstance(upper, dict) or set(upper) != set(PRIMITIVES):
        raise ValueError('each listed primitive requires its own uniform upper bound')
    risks = {name: ratio(upper[name]) for name in PRIMITIVES}
    size = document['hashoutput_cardinality_lower']
    if type(size) is not int or size < 1:
        raise ValueError('hashoutput_cardinality_lower must be a positive integer')
    risks[RECIPROCAL] = Fraction(1, size)
    denominator = lcm(*(r.denominator for r in risks.values()))
    leaf_values = [risks[call.split('(', 1)[0]] for call in calls]
    nums = [v.numerator * (denominator // v.denominator) for v in leaf_values]
    caps = [domain['outer_resource_caps'][name] for name in COUNTS]
    contributions = Counter()
    for coefficient, powers, leaf in terms:
        for index, exponent in powers:
            coefficient *= caps[index] ** exponent
        contributions[calls[leaf].split('(', 1)[0]] += coefficient * nums[leaf]
    numerator = sum(contributions.values())
    return {'common_denominator': denominator, 'outer_numerator': numerator,
            'contributions': dict(sorted(contributions.items())), 'experiment_weight': weight,
            'game_gap_tickets_upper': min(weight, weight * numerator // denominator),
            'domain_sha256': digest(domain), 'assumptions_sha256': digest(document),
            'scope': 'Conditional on the stated uniform primitive bounds, cardinality, feasible driver and game law.'}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    modes = cli.add_subparsers(dest='mode', required=True)
    prep = modes.add_parser('template')
    prep.add_argument('--epochs', type=int, required=True)
    prep.add_argument('--attempts', type=int, required=True)
    prep.add_argument('--commands', type=int)
    run = modes.add_parser('evaluate')
    run.add_argument('assumptions', type=Path)
    run.add_argument('--weight', type=int, required=True)
    args = cli.parse_args()
    try:
        if args.mode == 'template':
            result = template(args.epochs, args.attempts, args.commands)
        else:
            result = evaluate(json.loads(args.assumptions.read_bytes()), args.weight)
    except (ValueError, OSError) as exc:
        cli.exit(1, str(exc)+'\n')
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == '__main__':
    main()
