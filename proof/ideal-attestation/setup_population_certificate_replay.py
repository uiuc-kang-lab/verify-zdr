"""Independent integer replay of the local finite certificate rules in #310."""
from collections import Counter

from setup_population_certificate_data import array, canonical, digest, endpoint, exact_json, fields, mark, natural, validate


def _counts(entries, size, where):
    result = {}
    for entry in array(entries, where):
        if type(entry) is not list or len(entry) != 2:
            raise ValueError(where + " needs [row, positive integer] pairs")
        i = natural(entry[0], where + " row index")
        value = natural(entry[1], where + " allocation")
        if i >= size or not value or i in result:
            raise ValueError(where + " has an invalid or duplicate positive row allocation")
        result[i] = value
    return result


def _marks(table, counts, depth):
    by_row = {i: canonical(mark(table[i], depth)) for i in counts}
    masses, groups = Counter(), {}
    for i, key in by_row.items():
        masses[key] += counts[i]
        groups.setdefault(key, []).append(i)
    return by_row, masses, groups


def _portion(parent, by_row, masses, groups, chosen, child, mass):
    if chosen not in masses:
        raise ValueError("chosen mark has no positive parent occurrence")
    if any(i not in parent or by_row[i] != chosen for i in child):
        raise ValueError("child allocation outside its observed parent group")
    denominator = masses[chosen]
    for i in groups[chosen]:
        if child.get(i, 0) * denominator != parent[i] * mass:
            raise ValueError("child allocation changes an own conditional row fraction")


def _diagonal(left, right, matched):
    return all(matched[k] == min(left[k], right[k]) for k in left.keys() | right.keys())


def evaluate_witness(population, scale, rows):
    """Compute the report from sparse witness nodes, with no reported charges as input."""
    validate(population)
    exact_json(rows)
    scale = natural(scale, "scale")
    if not scale:
        raise ValueError("scale must be positive")
    nodes = {}
    for node in array(rows, "nodes"):
        if type(node) is not dict or "path" not in node:
            raise ValueError("malformed certificate node")
        path = tuple(natural(i, "edge index") for i in array(node["path"], "path"))
        if path in nodes:
            raise ValueError("duplicate node path")
        nodes[path] = node
    left, right = population["left"], population["right"]
    root_left = {i: row["weight"]*scale for i,row in enumerate(left) if row["weight"]}
    root_right = {i: row["weight"]*scale for i,row in enumerate(right) if row["weight"]}
    total = sum(row["weight"] for row in left)
    public = residual = 0
    maximal = True
    pending = [((), population["limit"] + 1, root_left, root_right)] if total else []
    while pending:
        path, remaining, lpar, rpar = pending.pop()
        if path not in nodes:
            raise ValueError(f"missing reached node {path}")
        node = nodes.pop(path)
        lc, rc = Counter(), Counter()
        if remaining == 0:
            fields(node, ("path", "matrix"), "terminal node")
            matched, lm, rm = Counter(), Counter(), Counter()
            left_key = {i: endpoint(left[i], population["strict"]) for i in lpar}
            right_key = {j: endpoint(right[j], population["strict"]) for j in rpar}
            for i, w in lpar.items():
                lm[left_key[i]] += w
            for j, w in rpar.items():
                rm[right_key[j]] += w
            seen = set()
            for cell in array(node["matrix"], "terminal matrix"):
                if type(cell) is not list or len(cell) != 3:
                    raise ValueError("expected [left row, right row, positive mass]")
                i, j, w = (natural(v, "terminal matrix entry") for v in cell)
                if i not in lpar or j not in rpar or not w or (i,j) in seen:
                    raise ValueError("invalid sparse terminal matrix cell")
                seen.add((i,j))
                lc[i] += w
                rc[j] += w
                if left_key[i] == right_key[j]:
                    matched[left_key[i]] += w
                else:
                    residual += w
            maximal &= _diagonal(lm, rm, matched)
        else:
            fields(node, ("path", "edges"), "public node")
            by_l, lm, lg = _marks(left, lpar, len(path))
            by_r, rm, rg = _marks(right, rpar, len(path))
            matched = Counter()
            for j, edge in enumerate(array(node["edges"], "edges")):
                fields(edge, ("left_mark","right_mark","left","right"), "edge")
                a, b = canonical(edge["left_mark"]), canonical(edge["right_mark"])
                ls = _counts(edge["left"], len(left), "edge left")
                rs = _counts(edge["right"], len(right), "edge right")
                w = sum(ls.values())
                if not w or w != sum(rs.values()):
                    raise ValueError("a sparse edge must carry equal positive column weights")
                _portion(lpar, by_l, lm, lg, a, ls, w)
                _portion(rpar, by_r, rm, rg, b, rs, w)
                lc.update(ls)
                rc.update(rs)
                if a != b:
                    public += w
                else:
                    matched[a] += w
                    next_remaining = 0 if edge["left_mark"][0] == "end" else remaining - 1
                    pending.append((path+(j,), next_remaining, ls, rs))
            maximal &= _diagonal(lm, rm, matched)
        if dict(lc) != lpar or dict(rc) != rpar:
            raise ValueError("outgoing marginals do not conserve every parent occurrence")
    if nodes:
        raise ValueError("certificate includes unreachable nodes")
    if public + residual > total * scale:
        raise ValueError("first-difference charges exceed the refined population")
    q = 1 << population["suffix_bits"]
    report = dict(total_weight=total, scale=scale, refined_public=public, refined_residual=residual,
                  suffix_tickets=q, budget=((public+residual)*q+scale-1)//scale, locally_maximal=maximal)
    return report


def replay(population, certificate):
    """Check the population binding, all local constraints, and the certificate's summary."""
    fields(certificate, ("version", "population_sha256", "scale", "nodes", "report"), "certificate")
    if natural(certificate["version"], "certificate version") != 1:
        raise ValueError("unsupported certificate version")
    report = evaluate_witness(population, certificate["scale"], certificate["nodes"])
    if certificate["population_sha256"] != digest(population):
        raise ValueError("certificate does not identify these input populations and settings")
    exact_json(certificate["report"])
    if canonical(certificate["report"]) != canonical(report):
        raise ValueError("reported charges or optimality differ from independent replay")
    return report
