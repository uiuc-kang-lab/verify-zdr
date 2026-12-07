"""Replay conditional whole-run response risk at one installed limit."""

import argparse
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import re


ORIGINAL = "fv-zdr/padded-v2-response-continuation-original/v1"
QUALIFICATION = "fv-zdr/padded-v2-response-continuation-qualification/v1"
REPORT = "fv-zdr/padded-v2-response-continuation-pricing/v1"
RANK_COUNT = 1 << 64


def fields(value, expected, label):
    if type(value) is not dict or value.keys() != set(expected):
        raise ValueError(f"wrong fields for {label}")


def digest(value, label):
    if type(value) is not str or not re.fullmatch("[0-9a-f]{64}", value):
        raise ValueError(f"invalid SHA-256 for {label}")
    return value


def matches(raw, expected, label):
    if type(raw) is not bytes or sha256(raw).hexdigest() != digest(expected, label):
        raise ValueError(f"bytes differ from selected SHA-256 for {label}")


def unique(pairs):
    document = {}
    for key, value in pairs:
        if key in document:
            raise ValueError("duplicate field in protected response input")
        document[key] = value
    return document


def pinned_document(raw, selected, label):
    matches(raw, selected, label)
    try:
        return json.loads(raw, object_pairs_hook=unique)
    except (UnicodeError, json.JSONDecodeError):
        raise ValueError(f"invalid protected JSON for {label}") from None


def check_scope(document, install, limit):
    candidate = document["limit"]
    if (type(candidate) is not type(limit) or candidate != limit
            or document["installation_sha256"] != install):
        raise ValueError("response input differs from exact installed scope")


def identifiers(records, key, label):
    if type(records) is not list:
        raise ValueError(f"expected an ordered list of {label}")
    seen = set()
    for record in records:
        if type(record) is not dict or key not in record:
            raise ValueError(f"missing identity for {label}")
        identity = digest(record[key], label)
        if identity in seen:
            raise ValueError(f"duplicate identity for {label}")
        seen.add(identity)
        yield identity, record


def roster(document, install, limit):
    fields(document, ("format", "installation_sha256", "limit", "environments"), "original law")
    if document["format"] != ORIGINAL:
        raise ValueError("wrong format for original response law")
    check_scope(document, install, limit)
    population = {}
    for env, environment in identifiers(document["environments"], "environment_sha256", "original environment"):
        fields(environment, ("environment_sha256", "rows"), "original environment")
        weights = {}
        for occurrence, row in identifiers(environment["rows"], "occurrence_sha256", "original occurrence"):
            fields(row, ("occurrence_sha256", "weight"), "original occurrence")
            weight = row["weight"]
            if type(weight) is not int or weight < 0:
                raise ValueError("original occurrence weight must be a nonnegative integer")
            weights[occurrence] = weight
        total = sum(weights.values())
        if total == 0:
            raise ValueError("each original environment must have positive total weight")
        population[env] = (total, weights)
    if not population:
        raise ValueError("original response law must include at least one environment")
    return population


def count_environment(rows, population, cutoff, authenticate):
    total, weights = population
    clean = matched = matched_clean = false_positive = false_negative = 0
    for occurrence, row in identifiers(rows, "occurrence_sha256", "qualified occurrence"):
        if occurrence not in weights:
            raise ValueError("qualification names an occurrence outside its original environment")
        weight = weights[occurrence]
        if row.get("kind") == "clean":
            fields(row, ("occurrence_sha256", "kind", "whole_run_sha256"), "clean occurrence")
            authenticate(row["whole_run_sha256"])
            clean += weight
        elif row.get("kind") == "response":
            expected = {"occurrence_sha256", "kind", "first_response_sha256", "rank", "prepared"}
            if "clean_remainder_sha256" in row:
                expected.add("clean_remainder_sha256")
            fields(row, expected, "response occurrence")
            rank, prepared = row["rank"], row["prepared"]
            if type(rank) is not int or not 0 <= rank < RANK_COUNT or type(prepared) is not bool:
                raise ValueError("expected an original u64 rank and Boolean preparation")
            authenticate(row["first_response_sha256"])
            enable = rank < cutoff
            if enable != prepared:
                if "clean_remainder_sha256" in row:
                    raise ValueError("clean remainder requires a matching installed prediction")
                false_positive += weight if enable else 0
                false_negative += weight if prepared else 0
            else:
                matched += weight
                if "clean_remainder_sha256" in row:
                    authenticate(row["clean_remainder_sha256"])
                    matched_clean += weight
        else:
            raise ValueError("expected qualified clean or first response occurrence")
    unknown = total - clean - matched - false_positive - false_negative
    remainder = matched - matched_clean
    first_lower = false_positive + false_negative
    upper = first_lower + unknown + remainder
    return {
        "original_weight": total,
        "clean_weight": clean,
        "false_positive_weight": false_positive,
        "false_negative_weight": false_negative,
        "unknown_weight": unknown,
        "matched_response_weight": matched,
        "certified_clean_remainder_weight": matched_clean,
        "unresolved_remainder_weight": remainder,
        "first_discrepancy_weight_lower": first_lower,
        "first_discrepancy_weight_upper": upper,
        "stopped_vote_gap_upper": str(Fraction(upper, total)),
    }


def price_fixed(original_raw, qualification_raw, *, original_sha256, qualification_sha256,
                installation_sha256, limit, read_evidence, expected_environment_sha256=None):
    """Check independently selected original and reviewer-qualified bytes, then price one limit."""
    if limit is not None and (type(limit) is not int or not 0 <= limit < RANK_COUNT):
        raise ValueError("installed response limit must be a u64 integer or null")
    install = digest(installation_sha256, "installed simulator")
    original = pinned_document(original_raw, original_sha256, "original law")
    population = roster(original, install, limit)
    if expected_environment_sha256 is not None:
        expected = digest(expected_environment_sha256, "selected environment")
        if population.keys() != {expected}:
            raise ValueError("original response law differs from the single selected environment")
    qualification = pinned_document(qualification_raw, qualification_sha256, "qualification")
    fields(qualification, ("format", "installation_sha256", "limit", "original_law_sha256", "environments"),
           "whole-run qualification")
    if qualification["format"] != QUALIFICATION or qualification["original_law_sha256"] != original_sha256:
        raise ValueError("qualification does not select this original response law")
    check_scope(qualification, install, limit)

    authenticated = set()

    def authenticate(pin):
        digest(pin, "execution evidence")
        if pin not in authenticated:
            matches(read_evidence(pin), pin, "execution evidence")
            authenticated.add(pin)

    cutoff = RANK_COUNT if limit is None else limit
    evidence = {}
    for env, environment in identifiers(qualification["environments"], "environment_sha256", "qualified environment"):
        fields(environment, ("environment_sha256", "rows"), "qualified environment")
        if env not in population:
            raise ValueError("qualification names an environment outside the original family")
        evidence[env] = environment["rows"]
    results = [count_environment(evidence.get(env, []), entry, cutoff, authenticate)
               for env, entry in population.items()]
    worst = max(Fraction(result["first_discrepancy_weight_upper"], result["original_weight"]) for result in results)
    return {
        "format": REPORT,
        "scope": "conditional_on_original_law_and_installed_whole_run_qualification",
        "installation_sha256": install,
        "original_law_sha256": original_sha256,
        "qualification_sha256": qualification_sha256,
        "limit": limit,
        "maximum_stopped_vote_gap_upper": str(worst),
        "environments": results,
    }


def parse_limit(text):
    if text == "all":
        return None
    if re.fullmatch("[0-9]{1,20}", text):
        limit = int(text)
        if limit < RANK_COUNT:
            return limit
    raise argparse.ArgumentTypeError("expected a decimal u64 integer or all")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path)
    parser.add_argument("qualification", type=Path)
    parser.add_argument("evidence_directory", type=Path, help="protected execution evidence named by SHA-256")
    parser.add_argument("--original-sha256", required=True)
    parser.add_argument("--qualification-sha256", required=True)
    parser.add_argument("--installation-sha256", required=True)
    parser.add_argument("--limit", required=True, type=parse_limit)
    args = parser.parse_args()
    try:
        result = price_fixed(
            args.original.read_bytes(), args.qualification.read_bytes(),
            original_sha256=args.original_sha256, qualification_sha256=args.qualification_sha256,
            installation_sha256=args.installation_sha256, limit=args.limit,
            read_evidence=lambda pin: (args.evidence_directory / pin).read_bytes(),
        )
    except OSError:
        parser.exit(1, "cannot read protected response input or execution evidence\n")
    except ValueError as error:
        parser.exit(1, str(error) + "\n")
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
