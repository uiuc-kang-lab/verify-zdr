"""Attach an installed simulator to a reviewed release at the original host tape weights."""
from fractions import Fraction


SELECTION = "fv-zdr/padded-v2-installed-response-selection/v1"
STATEMENT = "fv-zdr/padded-v2-installed-response-release/v1"
CORRESPONDENCE = "fv-zdr/padded-v2-response-endpoint-correspondence/v1"
SUBJECT = ("installation_sha256", "environment_sha256", "terminal_test_sha256")
INPUTS = ("original_law_sha256", "qualification_sha256")
EVIDENCE = ("conditional_population_identity_sha256", "middle_endpoint_evidence_sha256",
            "simulator_observation_correspondence_sha256")


def completed_interval(report, middle, release, response):
    arms = report["by_arm"]
    ideal, alternate = arms["reviewed_ideal"], arms["alternate"]
    real_low = max(0, Fraction(ideal["lower"]) - release)
    real_high = min(1, Fraction(ideal["upper"]) + release)
    sim_low = max(0, Fraction(alternate["lower"]) - response)
    sim_high = min(1, Fraction(alternate["upper"]) + response)
    low = max(real_low - sim_high, middle[0] - release - response)
    high = min(real_high - sim_low, middle[1] + release + response)
    return low, high


def endpoints(low, high):
    return {"lower": str(low), "upper": str(high)}


def evaluate(descriptor, manifest_pin, review_key, ideal_laws, terminal_test, tapes, reference, target,
             pricing, read_signed, read, parse, price_fixed, audit_middle):
    pricing.fields(descriptor, ("format", "observer_key_sha256", "statement_sha256", "signature_sha256"),
                   "installed response selection")
    if descriptor["format"] != SELECTION or descriptor["observer_key_sha256"] != review_key:
        raise ValueError("installed response selection needs the original release reviewer")
    for name in ("statement_sha256", "signature_sha256"):
        pricing.hash_pin(descriptor[name], name)
    body = read_signed(descriptor)
    pricing.fields(body, ("format", "manifest_sha256", *SUBJECT, "limit", "tapes"), "installed response statement")
    if (body["format"] != STATEMENT or body["manifest_sha256"] != manifest_pin
            or body["terminal_test_sha256"] != terminal_test):
        raise ValueError("installed response changes the reviewed manifest or terminal test")
    limit = body["limit"]
    if limit is not None and (type(limit) is not int or not 0 <= limit < 1 << 64):
        raise ValueError("installed response limit must be null or a u64")
    subject = {name: body[name] for name in SUBJECT}
    for name, pin in subject.items():
        pricing.hash_pin(pin, name)
        read(pin)
    selections = body["tapes"]
    if type(selections) is not dict or selections.keys() != ideal_laws.keys():
        raise ValueError("installed response needs the exact positive original tape support")
    prices = {}
    signed_intervals = {}
    for tape, selection in selections.items():
        if selection is None:
            prices[tape] = {"basis": "unqualified_tape", "gap_upper": "1"}
            continue
        pricing.fields(selection, (*INPUTS, "correspondence_sha256"), "installed response tape")
        for name, pin in selection.items():
            pricing.hash_pin(pin, name)
        link = parse(read(selection["correspondence_sha256"]))
        sources = tuple(k for k in ("middle_gap_upper", "middle_vote_audit_sha256") if k in link)
        if not sources:
            raise ValueError("installed response needs a middle comparison")
        pricing.fields(link, ("format", "context", *sources, *EVIDENCE), "installed response correspondence")
        context = {**subject, "manifest_sha256": manifest_pin, "limit": limit, "host_tape_sha256": tape,
                   "reviewed_ideal_law_sha256": ideal_laws[tape], **{name: selection[name] for name in INPUTS}}
        if link["format"] != CORRESPONDENCE or pricing.canonical(link["context"]) != pricing.canonical(context):
            raise ValueError("installed response correspondence changes the original tape or endpoints")
        for name in EVIDENCE:
            pricing.hash_pin(link[name], name)
            read(link[name])
        middle = (pricing.probability(link["middle_gap_upper"], "reviewed ideal to alternate endpoint gap")
                  if "middle_gap_upper" in link else Fraction(1))
        law, qualifier = (selection[name] for name in INPUTS)
        report = price_fixed(read(law), read(qualifier), original_sha256=law, qualification_sha256=qualifier,
                             installation_sha256=subject["installation_sha256"], limit=limit, read_evidence=read,
                             expected_environment_sha256=subject["environment_sha256"])
        response = Fraction(report["maximum_stopped_vote_gap_upper"])
        release = Fraction(reference[tape]["gap_upper"])
        prices[tape] = {"reviewed_application_upper": str(release), "middle_gap_upper": str(middle),
                        "installed_response_upper": str(response), "gap_upper": str(min(1, release+middle+response)),
                        "qualified_original_weight": report["environments"][0]["original_weight"],
                        **selection}
        if "middle_vote_audit_sha256" in link:
            vote_pin = link["middle_vote_audit_sha256"]
            pricing.hash_pin(vote_pin, "middle vote audit")
            votes = audit_middle(vote_pin, context)
            difference = votes["reviewed_ideal_minus_alternate"]
            low = max(-middle, Fraction(difference["lower"]))
            high = min(middle, Fraction(difference["upper"]))
            if low > high:
                raise ValueError("qualified votes contradict the signed middle gap ceiling")
            signed_intervals[tape] = completed_interval(votes, (low, high), release, response)
            final_low, final_high = signed_intervals[tape]
            prices[tape].update(middle_vote_audit=votes, middle_gap_upper=str(max(-low, high)),
                                gap_upper=str(max(-final_low, final_high)),
                                real_minus_installed=endpoints(final_low, final_high))
    weight = sum(w for _, w in tapes)
    upper = sum(w*Fraction(prices[t]["gap_upper"]) for t, w in tapes if w) / weight
    directional = {}
    if signed_intervals:
        for tape, price in prices.items():
            if tape not in signed_intervals:
                cap = Fraction(price["gap_upper"])
                signed_intervals[tape] = (-cap, cap)
        low, high = (sum(w * signed_intervals[t][k] for t, w in tapes if w) / weight for k in (0, 1))
        directional = {"original_weighted_real_minus_installed": endpoints(low, high),
                       "average_tape_absolute_upper": str(upper)}
        upper = max(-low, high)
    return {"scope": "selected_policy_test_environment_and_installed_response_rule",
            "status": "conditional_on_original_laws_and_endpoints", **subject, "limit": limit,
            "statement_sha256": descriptor["statement_sha256"], "per_tape": prices,
            "original_weighted_gap_upper": str(upper), "fits_target_conditionally": upper <= target, **directional}
