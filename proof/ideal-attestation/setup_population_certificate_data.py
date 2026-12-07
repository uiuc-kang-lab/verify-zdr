"""Version-1 finite population and lossless JSON value conventions for #310."""
import hashlib
import json
from pathlib import Path


def _unique(pairs):
    data = {}
    for key, value in pairs:
        if key in data:
            raise ValueError(f"duplicate JSON field {key!r}")
        data[key] = value
    return data


def _noninteger(token):
    raise ValueError(f"expected exact integer JSON, encountered {token!r}")


def load_json(path):
    """Load strict JSON, rejecting duplicate object keys and noninteger numbers."""
    return json.loads(Path(path).read_text(encoding="utf-8"), object_pairs_hook=_unique,
                      parse_float=_noninteger, parse_constant=_noninteger)


def canonical(value):
    return json.dumps(value, ensure_ascii=True, sort_keys=True, separators=(",", ":"), allow_nan=False)


def digest(population):
    return hashlib.sha256(canonical(population).encode("ascii")).hexdigest()


def fields(value, expected, where):
    if type(value) is not dict or set(value) != set(expected):
        raise ValueError(f"{where} requires exactly {', '.join(sorted(expected))}")


def natural(value, where):
    if type(value) is not int or value < 0:
        raise ValueError(f"{where} must be a nonnegative integer")
    return value


def array(value, where):
    if type(value) is not list:
        raise ValueError(f"{where} must be an array")
    return value


def exact_json(root):
    # The programmatic API can receive shared or cyclic Python containers.
    stack = [(root, False)]
    active, done = set(), set()
    while stack:
        value, leaving = stack.pop()
        if type(value) not in (dict, list):
            if value is not None and type(value) not in (int, str, bool):
                raise ValueError("only null, booleans, integers, strings, arrays and objects are accepted")
            continue
        key = id(value)
        if leaving:
            active.remove(key)
            done.add(key)
        elif key not in done:
            if key in active:
                raise ValueError("JSON values cannot contain a cyclic reference")
            if type(value) is dict and not all(type(k) is str for k in value):
                raise ValueError("JSON object keys must be strings")
            active.add(key)
            stack.append((value, True))
            children = value.values() if type(value) is dict else value
            stack.extend((child, False) for child in children)


def validate(population):
    """Check the finite input representation and public-function consistency."""
    fields(population, ("version", "limit", "strict", "suffix_bits", "left", "right"), "population")
    exact_json(population)
    if natural(population["version"], "version") != 1:
        raise ValueError("unsupported population version")
    limit = natural(population["limit"], "limit")
    natural(population["suffix_bits"], "suffix_bits")
    if type(population["strict"]) is not bool:
        raise ValueError("strict must be a boolean")
    gates, stops, decoder = {}, {}, {}
    totals = []
    for side in ("left", "right"):
        total = 0
        for i, row in enumerate(array(population[side], side)):
            where = f"{side}[{i}]"
            fields(row, ("weight", "attempts", "end", "history", "handoff", "residual"), where)
            total += natural(row["weight"], where + ".weight")
            attempts = array(row["attempts"], where + ".attempts")
            history = array(row["history"], where + ".history")
            gate = row["handoff"]
            if type(gate) is not bool:
                raise ValueError(where + ".handoff must be a boolean")
            h = canonical(history)
            if gates.setdefault(h, gate) != gate:
                raise ValueError("different gates on the same public history")
            end = row["end"]
            if end not in ("Limit", "Policy", "Terminal"):
                raise ValueError(where + ".end must be Limit, Policy or Terminal")
            residual = row["residual"]
            fields(residual, ("snapshot", "challenger", "words"), where + ".residual")
            for word in array(residual["words"], where + ".residual.words"):
                if natural(word, where + ".residual.words") >= 1 << 64:
                    raise ValueError("retained word is outside u64")
            if side == "left":
                if (len(attempts) > limit or (end == "Limit" and len(attempts) != limit)
                        or (end == "Policy" and len(attempts) >= limit)
                        or (end == "Terminal" and not attempts)):
                    raise ValueError(where + " contradicts the acquired setup horizon or end reason")
                if gate and (not attempts or end == "Terminal"):
                    raise ValueError(where + " cannot hand off from an empty or terminal acquisition")
            else:
                if len(attempts) != len(history):
                    raise ValueError(where + " needs one decoded attempt per measured event")
                if stops.setdefault(h, end) != end:
                    raise ValueError("different measured stop reasons on the same public history")
                # The trie interns each (prior public prefix, current V) once.
                prefix = 0
                for event, attempt in zip(history, attempts):
                    key = prefix, canonical(event)
                    encoded = canonical(attempt)
                    if key not in decoder:
                        decoder[key] = (len(decoder) + 1, encoded)
                    prefix, expected = decoder[key]
                    if expected != encoded:
                        raise ValueError("different attempts decoded from the same measured prefix")
        totals.append(total)
    if totals[0] != totals[1]:
        raise ValueError("both populations must have the same original total weight")


def mark(row, depth):
    if depth < len(row["attempts"]):
        return ["attempt", row["attempts"][depth]]
    return ["end", row["end"], row["history"], row["handoff"]]


def endpoint(row, strict):
    return canonical([row["history"], row["residual"] if strict or row["handoff"] else None])
