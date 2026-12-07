"""Inductive byte equality with the derived native store footprint."""

import subprocess


def check(z3, cases, image, interval):
    lower, upper = interval
    stores = {kind: set() for kind in ("stack", "tls", "image")}
    for row in cases:
        for kind in stores:
            stores[kind].update(row[kind + "_stores"])
    spans = []
    constraints = []
    for kind, offsets in stores.items():
        for k, n in sorted(offsets):
            if kind == "stack":
                base = f"(+ sp {k})"
            elif kind == "tls":
                if not -200 <= k < k + n <= 0:
                    raise ValueError("unexpected TLS location")
                base = f"(+ tp {k})"
            else:
                absolute = int(k, 16)
                if not any(
                    flags == 6 and va <= absolute and absolute + n <= va + size
                    for flags, va, _, _, size in image.loads
                ):
                    raise ValueError("external store lies outside writable image")
                base = str(absolute)
            spans.append(f"(and (<= {base} a) (< a (+ {base} {n})))")
    for flags, va, _, _, size in image.loads:
        if flags == 6:
            constraints.append(f"(or (<= {va + size} lo) (<= sp {va}))")
    # Adjacent bytes to SP and disjoint, valid image/TLS objects are ordinary
    # storage premises. The store footprint, width and kernel pointer are derived.
    constraints.append("(or (<= tp lo) (<= sp (- tp 200)))")
    common = f"""
        (set-logic QF_AUFLIA)
        (declare-const sp Int) (declare-const tp Int)
        (declare-const k Int) (declare-const a Int) (declare-const v Int)
        (define-fun lo () Int (+ sp {lower}))
        (define-fun hi () Int (+ sp {upper}))
        (declare-const mem (Array Int Int))
        (define-fun next () (Array Int Int) (store mem a v))
        (assert (and {" ".join(constraints)}))
        (assert (and (<= lo k) (< k hi)))
        (assert (or {" ".join(spans)}))
        (check-sat)
        (push) (assert (distinct (select next k) (select mem k))) (check-sat) (pop)
        (push) (assert (= (select mem k) 173)) (assert (= (select next k) 173)) (check-sat) (pop)
    """

    def run(query):
        p = subprocess.run(
            [z3, "-in"], input=query, text=True, capture_output=True, check=True
        )
        if p.stderr:
            raise ValueError(p.stderr)
        return p.stdout.split()

    if run(common) != ["sat", "unsat", "sat"]:
        raise ValueError("native-store preservation or nonzero witness failed")
    # This overstrong interval includes an actual native store. A change is feasible.
    wrong = common.replace(f"(+ sp {upper})", "(+ sp 0)")
    if run(wrong) != ["sat", "sat", "sat"]:
        raise ValueError("wrong upper endpoint did not admit an overwritten byte")
    return {
        "base": "connected_close_entry_sp",
        "half_open_interval": list(interval),
        "preserved_bytes": upper - lower,
        "additional_zero_bytes": 0,
        "deepest_stack_byte_access": min(
            k
            for row in cases
            for kind in ("stack_reads", "stack_stores")
            for k, _ in row[kind]
        ),
        "nearest_stack_clearance": min(k for k, _ in stores["stack"]) - upper,
        "induction": "arbitrary byte, arbitrary original value, one enumerated store, hence all finite prefixes",
        "controls": [
            "arbitrary_preexisting_nonzero_can_survive",
            "extension_to_active_sp_can_change",
        ],
    }
