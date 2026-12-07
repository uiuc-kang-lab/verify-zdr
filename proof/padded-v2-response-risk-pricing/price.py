"""Price an installed limit or minimize local response misses on fixed finite populations."""

import argparse
from fractions import Fraction
from hashlib import sha256
from heapq import heapify, heappop, heappush
import json
from pathlib import Path
import re


POPULATIONS = "fv-zdr/padded-v2-response-risk-populations/v1"
REPORT = "fv-zdr/padded-v2-response-risk-pricing/v1"
RANK_COUNT = 1 << 64


def fields(value, expected, label):
    if type(value) is not dict or value.keys() != set(expected):
        raise ValueError(f"wrong fields for {label}")


def original_weights(document, *, fixed_cutoff=None):
    """Count misses at an installed cutoff, or build the exact minimax sweep from zero."""
    fields(document, ("format", "environments"), "response population selection")
    environments = document["environments"]
    if document["format"] != POPULATIONS or type(environments) is not list or not environments:
        raise ValueError("expected a nonempty finite response environment family")
    totals, initial, changes = [], [], {}
    cutoff = 0 if fixed_cutoff is None else fixed_cutoff
    for index, environment in enumerate(environments):
        fields(environment, ("rows",), "response environment")
        if type(environment["rows"]) is not list:
            raise ValueError("expected ordered original response rows")
        total = misses = 0
        for row in environment["rows"]:
            kind = row.get("kind") if type(row) is dict else None
            if kind == "no_prediction" or kind == "unknown":
                fields(row, ("kind", "weight"), "original response row")
            elif kind == "response":
                fields(row, ("kind", "weight", "rank", "prepared"), "classified original response row")
                if (type(row["rank"]) is not int or not 0 <= row["rank"] < RANK_COUNT
                        or type(row["prepared"]) is not bool):
                    raise ValueError("expected an original u64 rank and Boolean preparation")
            else:
                raise ValueError("unknown original response row classification")
            weight = row["weight"]
            if type(weight) is not int or weight < 0:
                raise ValueError("original response row weight must be a nonnegative integer")
            total += weight
            if kind == "unknown":
                misses += weight
            elif kind == "response" and weight:
                prepared = row["prepared"]
                if (row["rank"] < cutoff) != prepared:
                    misses += weight
                if fixed_cutoff is None:
                    # response_choice::pick first enables this rank at rank + 1.
                    at_cutoff = changes.setdefault(row["rank"] + 1, {})
                    at_cutoff[index] = at_cutoff.get(index, 0) + (-weight if prepared else weight)
        if total == 0:
            raise ValueError("each original response environment must have positive total weight")
        totals.append(total)
        initial.append(misses)
    return totals, initial, changes


def minimax_cutoff(totals, initial, changes, cutoffs):
    misses = initial.copy()
    rates = [Fraction(miss, total) for miss, total in zip(misses, totals, strict=True)]
    heap = [(-rate, index) for index, rate in enumerate(rates)]
    heapify(heap)
    best_cutoff, best_risk = 0, -heap[0][0]
    for cutoff in cutoffs:
        for index, delta in changes[cutoff].items():
            if delta:
                misses[index] += delta
                rates[index] = Fraction(misses[index], totals[index])
                heappush(heap, (-rates[index], index))
        while heap[0][0] != -rates[heap[0][1]]:
            heappop(heap)
        worst = -heap[0][0]
        if worst < best_risk:
            best_cutoff, best_risk = cutoff, worst
        # Drop stale entries in bulk to keep the heap proportional to the family size.
        if len(heap) > 2 * len(totals):
            heap = [(-rate, index) for index, rate in enumerate(rates)]
            heapify(heap)
    return best_cutoff


def price(document):
    """Price one shared limit using threshold-independent qualified original rows."""
    totals, misses, changes = original_weights(document)
    cutoffs = sorted(changes)
    best = minimax_cutoff(totals, misses, changes, cutoffs)
    for cutoff in cutoffs:
        if cutoff > best:
            break
        for index, delta in changes[cutoff].items():
            misses[index] += delta
    return report(totals, misses, None if best == RANK_COUNT else best, "finite_enumerated_local_response_risk")


def price_fixed(document, limit):
    """Price the supplied Rust Option<u64> limit on rows qualified at that limit."""
    if limit is not None and (type(limit) is not int or not 0 <= limit < RANK_COUNT):
        raise ValueError("installed response limit must be a u64 integer or null")
    totals, misses, _ = original_weights(document, fixed_cutoff=RANK_COUNT if limit is None else limit)
    return report(totals, misses, limit, "finite_enumerated_installed_response_risk")


def report(totals, misses, limit, scope):
    rates = [Fraction(miss, total) for miss, total in zip(misses, totals, strict=True)]
    return {
        "format": REPORT,
        "scope": scope,
        "limit": limit,
        "maximum_miss_upper": str(max(rates)),
        "environments": [
            {"original_weight": total, "miss_weight_upper": miss, "miss_upper": str(rate)}
            for total, miss, rate in zip(totals, misses, rates, strict=True)
        ],
    }


def unique(pairs):
    document = {}
    for key, value in pairs:
        if key in document:
            raise ValueError("duplicate field in protected response populations")
        document[key] = value
    return document


def parse_limit(text):
    if text == "all":
        return None
    if re.fullmatch("[0-9]{1,20}", text):
        limit = int(text)
        if limit < RANK_COUNT:
            return limit
    raise argparse.ArgumentTypeError("expected a decimal u64 integer or all")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("populations", type=Path, help="protected original population JSON")
    parser.add_argument("--sha256", help="independently selected digest of the original population JSON")
    parser.add_argument("--limit", type=parse_limit, default=argparse.SUPPRESS,
                        help="price the installed decimal u64 limit or all")
    args = parser.parse_args()
    try:
        raw = args.populations.read_bytes()
        if args.sha256 is not None and (not re.fullmatch("[0-9a-f]{64}", args.sha256)
                                       or sha256(raw).hexdigest() != args.sha256):
            raise ValueError("protected response populations differ from the selected SHA-256")
        document = json.loads(raw, object_pairs_hook=unique)
        result = price_fixed(document, args.limit) if hasattr(args, "limit") else price(document)
    except OSError:
        parser.exit(1, "cannot read the protected response populations\n")
    except (UnicodeError, json.JSONDecodeError):
        parser.exit(1, "invalid protected response population JSON\n")
    except ValueError as error:
        parser.exit(1, str(error) + "\n")
    print(json.dumps(result, sort_keys=True))
