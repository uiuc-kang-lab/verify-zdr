"""Rebuild each arm's attached roster and uncovered weight from selected finite tables."""
from collections import Counter
from fractions import Fraction


POPULATION = "fv-zdr/padded-v2-original-packet-population/v1"
ATTACHMENT = "fv-zdr/padded-v2-original-packet-attachment/v1"
CUT = "fv-zdr/padded-v2-original-packet-cut-binding/v1"
NATIVE_KINDS = ("returned_response", "terminal_receive", "pending_receive")


def original_population(document, shared, pricing):
    pricing.fields(document, ("format", "roster_sha256", "rows"), "original packet population")
    if document["format"] != POPULATION or document["roster_sha256"] != shared["roster_sha256"]:
        raise ValueError("packet population belongs to another selected roster")
    if type(document["rows"]) is not list:
        raise ValueError("expected ordered original roster rows")
    rows = []
    for row in document["rows"]:
        pricing.fields(row, ("row_sha256", "weight"), "original roster row")
        pricing.hash_pin(row["row_sha256"], "original roster row")
        rows.append((row["row_sha256"], pricing.natural(row["weight"], "original roster row weight")))
    if sum(weight for _, weight in rows) != shared["roster_mass"]:
        raise ValueError("original roster rows have a different mass")
    return rows


def fiber(rows, row_pin, roles, pricing, cut_bindings):
    if type(rows) is not list:
        raise ValueError("expected ordered conditional attachment atoms")
    weights = []
    decisions = {}
    for row in rows:
        pricing.fields(row, ("attachment_sha256", "weight", "reserve", "cut_certificate_sha256"),
                       "conditional attachment atom")
        pin = row["attachment_sha256"]
        pricing.hash_pin(pin, "conditional attachment atom")
        roles[f"atom.{pin}"] = pin
        weight = pricing.natural(row["weight"], "original conditional weight")
        reserve = pricing.natural(row["reserve"], "original root reserve")
        certificate = row["cut_certificate_sha256"]
        covered = certificate is not None
        if covered:
            pricing.hash_pin(certificate, "typed cut certificate")
            roles[f"cut.{certificate}"] = certificate
            if cut_bindings is not None and cut_bindings.setdefault(certificate, (row_pin, pin)) != (row_pin, pin):
                raise ValueError("one typed cut certificate names different original attachment rows")
        if decisions.setdefault(pin, (covered, reserve)) != (covered, reserve):
            raise ValueError(f"repeated attachment disagrees on coverage or reserve for roster row {row_pin}")
        weights.append((pin, weight, reserve, certificate))
    return weights


def replay(document, *, orientation, tape_pin, population_pin, population, arm, claim, pricing,
           cut_scope=None, read_certificate=None, replay_native=None):
    pricing.fields(document, ("format", "orientation", "host_tape_sha256", "population_sha256", "copies", "kernels"),
                   "original packet attachment")
    recorded = (document["format"], document["orientation"], document["host_tape_sha256"], document["population_sha256"])
    if recorded != (ATTACHMENT, orientation, tape_pin, population_pin):
        raise ValueError("packet attachment belongs to a different orientation, tape or original population")
    copies = pricing.natural(document["copies"], "conditional kernel normalization", 1)
    kernels = document["kernels"]
    if type(kernels) is not dict or kernels.keys() != {pin for pin, _ in population}:
        raise ValueError("conditional kernel must name every original roster row")
    roles = {}
    bindings = {} if cut_scope is not None else None
    fibers = {pin: fiber(rows, pin, roles, pricing, bindings) for pin, rows in kernels.items()}
    positive = {pin for pin, weight in population if weight > 0}
    if any(sum(weight for _, weight, _, _ in fibers[pin]) != copies for pin in positive):
        raise ValueError("conditional kernel does not preserve the selected original multiplicity")
    roots = []
    root_ids = []
    certificate_weights = Counter()
    for pin, original in population:
        for atom, weight, reserve, certificate in fibers[pin]:
            attached = original * weight
            roots.append({"weight": attached, "reserve": reserve})
            root_ids.append(atom)
            certificate_weights[certificate] += attached
    if roots != arm["roots"]:
        raise ValueError("priced roots differ from the ordered original attachment products")
    total = sum(root["weight"] for root in roots)
    uncovered = certificate_weights[None]
    if uncovered != claim["uncovered_weight"] or total != claim.get("total_weight", total):
        raise ValueError("claimed uncovered or total weight differs from the original attachment")
    report = {"copies": copies, "root_count": len(roots), "original_weight": total, "uncovered_weight": uncovered}
    if bindings is not None:
        native = {}
        kind_weights = dict.fromkeys(NATIVE_KINDS, 0)
        scope = {**cut_scope, "orientation": orientation, "host_tape_sha256": tape_pin,
                 "population_sha256": population_pin}
        for pin, (row, atom) in bindings.items():
            certificate = read_certificate(pin)
            expected = {"format": CUT, **scope, "packet_row_sha256": row, "attachment_sha256": atom}
            fields = (*expected, "typed_cut_sha256")
            if type(certificate) is dict and "native_replay_sha256" in certificate:
                fields += ("native_replay_sha256",)
            pricing.fields(certificate, fields, "context-bound typed cut")
            if any(type(certificate[key]) is not type(value) or certificate[key] != value
                   for key, value in expected.items()):
                raise ValueError("typed cut certificate belongs to a different original attachment or proof scope")
            witness = certificate["typed_cut_sha256"]
            pricing.hash_pin(witness, "original typed-cut evidence")
            roles[f"typed_cut.{witness}"] = witness
            if "native_replay_sha256" in certificate:
                source = certificate["native_replay_sha256"]
                pricing.hash_pin(source, "signed native cutoff request")
                roles[f"native_replay.{source}"] = source
                cut = replay_native(expected, witness, source)
                weight = certificate_weights[pin]
                kind_weights[cut["kind"]] += weight
                native[pin] = {**cut, "original_attached_weight": weight}
        native_weight = sum(kind_weights.values())
        residual = total - native_weight
        report["native_cut_weights"] = {
            "native_replayed": native_weight,
            "typed_only": residual - uncovered,
            "absent": uncovered,
            "kind_intervals": {kind: {"lower": weight, "upper": weight + residual}
                               for kind, weight in kind_weights.items()},
        }
        report["context_bound_cut_artifacts"] = len(bindings)
        if native:
            report["replayed_native_cuts"] = native
    return report, roles, root_ids


def mixture_intervals(tapes, prices, arms):
    tape_mass = sum(weight for _, weight in tapes)
    report = {}
    for arm in arms:
        sums = {kind: [Fraction(), Fraction()] for kind in (*NATIVE_KINDS, "other")}
        for pin, weight in tapes:
            if not weight:
                continue
            attachment = prices[pin]["audited_original_attachments"][arm]
            scale = Fraction(weight, tape_mass * attachment["original_weight"])
            cuts = attachment["native_cut_weights"]
            intervals = {**cuts["kind_intervals"],
                         "other": {"lower": 0, "upper": cuts["typed_only"] + cuts["absent"]}}
            for kind, limits in intervals.items():
                sums[kind][0] += scale * limits["lower"]
                sums[kind][1] += scale * limits["upper"]
        report[arm] = {kind: {"lower": str(low), "upper": str(high)} for kind, (low, high) in sums.items()}
    return report
