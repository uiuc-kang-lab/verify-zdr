"""Charge original paired final-ballot disagreement for the singleton tester."""

from collections import Counter


FORMAT = "fv-zdr/padded-v2-same-row-ballot-selection/v1"
STATEMENT = "fv-zdr/padded-v2-original-singleton-ballots/v1"
TEST = "fv-zdr/padded-v2-finite-terminal-test/v1"
JOURNAL = "fv-zdr/padded-v2-original-terminal-journal/v1"


def load(descriptor, context, requests, pricing, read_signed):
    pins = ("statement_sha256", "signature_sha256", "observer_key_sha256")
    pricing.fields(descriptor, ("format", *pins), "same-row ballot selection")
    if descriptor["format"] != FORMAT:
        raise ValueError("unexpected same-row ballot selection")
    roles = {f"same_row_ballot.{name}": descriptor[name] for name in pins}
    for role, pin in roles.items():
        pricing.hash_pin(pin, role)
    body = read_signed(descriptor)
    pricing.fields(body, ("format", "context", "tapes"), "signed original same-row ballots")
    if body["format"] != STATEMENT or pricing.canonical(body["context"]) != pricing.canonical(context):
        raise ValueError("signed same-row ballots belong to a different experiment scope")
    tapes = body["tapes"]
    if type(tapes) is not dict or tapes.keys() != requests.keys():
        raise ValueError("same-row ballots need the exact positive-weight original tape support")
    for tape, selected in tapes.items():
        pricing.fields(selected, ("price_request_sha256", "rows"), "signed original tape ballots")
        if selected["price_request_sha256"] != requests[tape]:
            raise ValueError("same-row ballots change the original tape pricing request")
        if type(selected["rows"]) is not dict:
            raise ValueError("expected same-row ballot evidence by original roster row digest")
    return {tape: entry["rows"] for tape, entry in tapes.items()}, roles


def test_cases(document, pricing):
    pricing.fields(document, ("format", "by_tape"), "original finite terminal test")
    if document["format"] != TEST or type(document["by_tape"]) is not dict:
        raise ValueError("unexpected original finite terminal test")
    for tape, cases in document["by_tape"].items():
        pricing.hash_pin(tape, "original terminal-test tape")
        if type(cases) is not dict:
            raise ValueError("expected finite terminal-test cases keyed by full journal")
        for history, vote in cases.items():
            pricing.hash_pin(history, "original terminal-test full journal")
            if type(vote) is not bool:
                raise ValueError("expected a Boolean original terminal-test result")
    return document["by_tape"]


def terminal_vote(document, tape, row, arm, cases, roles, pricing):
    fields = ("format", "host_tape_sha256", "packet_row_sha256", "orientation", "history_sha256")
    if type(document) is dict and "trace_sha256" in document:
        fields += ("trace_sha256",)
    pricing.fields(document, fields,
                   "original terminal journal")
    scope = (document["format"], document["host_tape_sha256"], document["packet_row_sha256"], document["orientation"])
    if scope != (JOURNAL, tape, row, arm):
        raise ValueError("terminal journal belongs to a different original tape, roster row or arm")
    pin = document["history_sha256"]
    pricing.hash_pin(pin, "original terminal full journal")
    roles[f"same_row_ballot.full_journal.{pin}"] = pin
    return cases.get(tape, {}).get(pin)


def charge(rows, population, pricing, replay_pair=None, replay_sync=None, *, plan_sampling=False,
           lawful_selected_policy=False):
    if not rows.keys() <= {pin for pin, _ in population}:
        raise ValueError("same-row ballots name a different original roster row")
    verified = {}
    replayed = None
    synchronized = None
    roles = {}
    for pin, pair in rows.items():
        journals = type(pair) is dict and ("real_journal_sha256" in pair or "ideal_journal_sha256" in pair)
        has_sync = type(pair) is dict and "synchronization_sha256" in pair
        fields = ("real_journal_sha256", "ideal_journal_sha256") if journals else ("real", "ideal")
        if has_sync:
            fields = ("synchronization_sha256",)
        pricing.fields(pair, (*fields, "authority_sha256"), "original final ballot pair")
        authority = pair["authority_sha256"]
        pricing.hash_pin(authority, "original ballot pair authority")
        roles[f"same_row_ballot.authority.{pin}"] = authority
        if has_sync:
            if synchronized is None:
                synchronized = set()
            if replay_sync is None:
                raise ValueError("synchronized original ballots need qualified public actions")
            if replay_sync(pin, pair["synchronization_sha256"], roles):
                synchronized.add(pin)
                verified[pin] = False
            continue
        if journals:
            if replayed is None:
                replayed = set()
            if replay_pair is None:
                raise ValueError("original terminal journals require the selected finite terminal test")
            real, ideal = replay_pair(pin, pair, roles)
            if real is None or ideal is None:
                continue
            replayed.add(pin)
        else:
            real, ideal = pair["real"], pair["ideal"]
            if type(real) is not bool or type(ideal) is not bool:
                raise ValueError("expected the two original Boolean final ballots")
        verified[pin] = real != ideal
    unresolved = sum(weight for pin, weight in population if pin not in verified)
    disagreement = sum(weight for pin, weight in population if verified.get(pin, False))
    report = {"qualified_disagreement_weight": disagreement, "unresolved_weight": unresolved,
              "disagreement_weight_upper": disagreement + unresolved}
    if replayed is not None:
        report["terminal_test_replayed_weight"] = sum(weight for pin, weight in population if pin in replayed)
    if synchronized is not None:
        synchronized_weight = sum(weight for pin, weight in population if pin in synchronized)
        report["synchronized_ballot_weight"] = synchronized_weight
        report["policy_uniform_disagreement_weight_upper"] = sum(weight for _, weight in population) - synchronized_weight
    if plan_sampling:
        occurrences = []
        start = 0
        for index, (pin, weight) in enumerate(population):
            unit = {"index": index, "row_sha256": pin, "weight": weight}
            if synchronized is not None and pin in synchronized:
                unit["classification"] = "synchronized"
            elif lawful_selected_policy and verified.get(pin, False):
                unit["classification"] = "witnessed_disagreement"
            else:
                unit.update(classification="residual", residual_start=start)
                start += weight
            occurrences.append(unit)
        report["sampling_occurrences"] = occurrences
    return report, roles


def journal_distance(population, journals):
    """Lower-bound marginal overlap for one selected policy and host tape."""
    real, ideal = Counter(), Counter()
    total = 0
    for row, weight in population:
        total += weight
        if row in journals["real"]:
            real[journals["real"][row]] += weight
        if row in journals["ideal"]:
            ideal[journals["ideal"][row]] += weight
    overlap = sum(min(count, ideal[history]) for history, count in real.items())
    real_known = sum(real.values())
    ideal_known = sum(ideal.values())
    return {"original_weight": total, "real_known_weight": real_known,
            "ideal_known_weight": ideal_known, "overlap_weight_lower": overlap,
            "complete_marginals": real_known == ideal_known == total}
