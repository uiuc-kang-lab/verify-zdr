"""Exact integer encoding of the 64-bit modular arithmetic in BPE's overlap plan."""

import re
from functools import cache

from kv_lifetime_machine import require


def parse(text):
    items = iter(re.findall(r"\(|\)|[^\s()]+", text))

    def term(v):
        if v != "(":
            return v
        out = []
        for child in items:
            if child == ")":
                return tuple(out)
            out.append(term(child))
        raise ValueError("incomplete SMT expression")

    parsed = term(next(items))
    require(next(items, None) is None, "extra SMT expressions")
    return parsed


def integer_query(checks):
    lines = ["(set-logic QF_UFLIA)"]
    names = {}

    @cache
    def translate(node):
        if isinstance(node, str):
            if node in ("true", "false"):
                return node, 0
            if node not in names:
                lines.extend(
                    [
                        f"(declare-const {node} Int)",
                        f"(assert (and (<= 0 {node}) (< {node} {1 << 64})))",
                    ]
                )
                names[node] = 64
            return node, 64
        op, *args = node
        if op == "_":
            width = int(args[1])
            return str(int(args[0][2:])), width
        terms = [translate(a) for a in args]
        vs = [a for a, _ in terms]
        w = terms[0][1] if terms else 0

        def call(fn, *vals):
            return "(" + fn + " " + " ".join(vals) + ")"

        def mod(v, n):
            return call("mod", v, str(1 << n))

        if op in ("=", "distinct", "and", "or", "not"):
            v = call(op, *vs)
            result = 0
        elif op == "ite":
            v = call(op, *vs)
            result = terms[1][1]
        elif op in ("bvult", "bvule", "bvugt", "bvuge"):
            v = call(
                {"bvult": "<", "bvule": "<=", "bvugt": ">", "bvuge": ">="}[op], *vs
            )
            result = 0
        elif op in ("bvadd", "bvsub"):
            v = mod(call("+" if op == "bvadd" else "-", *vs), w)
            result = w
        elif op == "bvshl":
            require(args[1][0] == "_", "symbolic shift")
            shift = int(vs[1])
            v = mod(call("*", vs[0], str(1 << shift)), w)
            result = w
        elif op == "bvand":
            require(args[1][0] == "_", "symbolic mask")
            mask = int(vs[1])
            require(mask & (mask + 1) == 0, "non-low-bit mask")
            v = call("mod", vs[0], str(mask + 1))
            result = w
        elif isinstance(op, tuple) and op[:2] == ("_", "extract"):
            high, low = map(int, op[2:])
            result = high - low + 1
            v = mod(call("div", vs[0], str(1 << low)), result)
        elif isinstance(op, tuple) and op[:2] == ("_", "zero_extend"):
            return vs[0], w + int(op[2])
        elif isinstance(op, str) and re.fullmatch(r"read(8|32|64|128)", op):
            n = int(op[4:])
            if op not in names:
                lines.append(f"(declare-fun {op} (Int) Int)")
                names[op] = n
            v = mod(call(op, *vs), n)
            result = n
        else:
            raise ValueError(f"unsupported BPE word geometry operator {op}")
        name = "expr" + str(len(lines))
        lines.append(f"(define-fun {name} () {'Bool' if result == 0 else 'Int'} {v})")
        return name, result

    result = {k: translate(parse(v))[0] for k, v in checks.items()}
    return "\n".join(lines) + "\n", result
