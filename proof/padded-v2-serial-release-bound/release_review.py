"""Bind reviewed deployment premises to the exact replay inputs."""

from fractions import Fraction


FORMAT = "fv-zdr/padded-v2-release-review-selection/v1"
STATEMENT = "fv-zdr/padded-v2-release-review/v1"
ARM_LAW = "fv-zdr/padded-v2-reviewed-original-arm-law/v1"
ALL_POLICY_SCOPE = ("all_action_support_sha256", "root_assignment_sha256", "timing_assignment_sha256")
ALL_POLICY_COVERAGE = "all_policy_packet_coverage_sha256"
ALL_TEST_INPUT = "all_terminal_tests_evidence_sha256"
ALL_TEST_FORMAT = "fv-zdr/padded-v2-full-journal-application-qualification/v1"
PARTIAL_VIEW_FORMAT = "fv-zdr/padded-v2-full-journal-application-qualification/v2"
VIEW_POPULATION = "fv-zdr/padded-v2-stopped-view-population/v1"
ALL_TEST_ARM = ("test_independent_execution_law_sha256", "credited_tape_correspondence_sha256",
                "terminal_scoring_correspondence_sha256")
NATIVE_CUT_KIND_RATES = "native_cut_kind_rates"
NATIVE_CUT_KINDS = ("returned_response", "terminal_receive", "pending_receive")
PREMISES = (
    "deployment_and_exclusive_custody_sha256",
    "allowed_host_strategy_coverage_sha256",
    "workload_and_roster_realization_sha256",
    "deployment_observation_and_timing_sha256",
)
TAPE = ("price_request_sha256", "original_real_law_sha256", "original_ideal_law_sha256",
        "primitive_qualification_sha256")


def load(descriptor, selection, requests, pricing, read_signed):
    pricing.fields(descriptor, ("format", "statement_sha256", "signature_sha256", "observer_key_sha256"),
                   "signed release review selection")
    if descriptor["format"] != FORMAT:
        raise ValueError("unexpected signed release review selection")
    roles = {f"release_review.{name}": pin for name, pin in descriptor.items() if name != "format"}
    for role, pin in roles.items():
        pricing.hash_pin(pin, role)
    body = read_signed(descriptor)
    direct_ballots = "same_row_ballots_sha256" in selection
    fields = ("format", "context", "premises", "tapes", "lifecycle")
    if not direct_ballots:
        fields += ("primitive_reviewer_key_sha256",)
    pricing.fields(body, fields, "signed release review")
    expected = {name: value for name, value in selection.items() if name != "qualification_sha256"}
    if body["format"] != STATEMENT or pricing.canonical(body["context"]) != pricing.canonical(expected):
        raise ValueError("signed release review belongs to a different manifest selection")
    pricing.fields(body["premises"], PREMISES, "reviewed release premises")
    roles.update({f"release_review.premises.{name}": pin for name, pin in body["premises"].items()})
    if not direct_ballots:
        roles["release_review.primitive_reviewer_key_sha256"] = body["primitive_reviewer_key_sha256"]
    if type(body["tapes"]) is not dict or body["tapes"].keys() != requests.keys():
        raise ValueError("release review needs the exact positive-weight original tape support")
    for tape, inputs in body["tapes"].items():
        tape_fields = TAPE[:-1] if direct_ballots else TAPE
        if selection.get("all_terminal_tests", False):
            tape_fields += (ALL_TEST_INPUT,)
        pricing.fields(inputs, tape_fields, "reviewed original tape inputs")
        if inputs["price_request_sha256"] != requests[tape]:
            raise ValueError("release review changes the original tape's pricing request")
        roles.update({f"release_review.tape.{tape}.{name}": pin for name, pin in inputs.items()
                      if name != ALL_TEST_INPUT or pin is not None})
    for role, pin in roles.items():
        pricing.hash_pin(pin, role)
    return body, roles


def all_test_inputs(document, selection, tape, original, pricing):
    """Bind both arms' semantic qualifications to the selected original experiment."""
    extended = isinstance(document, dict) and document.get("format") == PARTIAL_VIEW_FORMAT
    fields = ("format", "context", "full_view_identity_sha256", "arms")
    pricing.fields(document, (*fields, "populations", "selected_test_projection_sha256") if extended else fields,
                   "full-journal application qualification")
    context = {k: selection[k] for k in ("profile_sha256", "proof_sha256", "host_law_sha256",
                                         "host_policy_sha256", "population_audit_sha256", "same_row_ballots_sha256")}
    context.update(host_tape_sha256=tape, **{k: original[k] for k in TAPE[:-1]})
    if document["format"] not in (ALL_TEST_FORMAT, PARTIAL_VIEW_FORMAT) or pricing.canonical(document["context"]) != pricing.canonical(context):
        raise ValueError("full-journal qualification changes the original tape, laws, policy or packet selection")
    roles = {"full_view_identity_sha256": document["full_view_identity_sha256"]}
    pricing.fields(document["arms"], ("real", "ideal"), "full-journal application arms")
    for arm, promises in document["arms"].items():
        pricing.fields(promises, ALL_TEST_ARM, f"full-journal {arm} arm qualification")
        roles.update({f"{arm}.{key}": promises[key] for key in ALL_TEST_ARM})
    if extended:
        roles["selected_test_projection_sha256"] = document["selected_test_projection_sha256"]
        pricing.fields(document["populations"], ("real", "ideal"), "original stopped-view populations")
        for arm, entry in document["populations"].items():
            pricing.fields(entry, ("population_sha256", "resolved_views"), "partial stopped-view evidence")
            roles[f"{arm}.population_sha256"] = entry["population_sha256"]
    for role, digest in roles.items():
        pricing.hash_pin(digest, role)
    return roles


def partial_view_bound(document, pricing, read_population):
    """Compare certified complete views under the original conditional arm laws."""
    masses = {}
    totals = {}
    roles = {}
    resolved = {}
    for arm, entry in document["populations"].items():
        population = read_population(entry["population_sha256"])
        pricing.fields(population, ("format", "context", "realization_sha256", "weights"),
                       "original stopped-view population")
        expected = {**document["context"], "orientation": arm,
                    "full_view_identity_sha256": document["full_view_identity_sha256"]}
        if (population["format"] != VIEW_POPULATION
                or pricing.canonical(population["context"]) != pricing.canonical(expected)):
            raise ValueError("stopped-view population changes the reviewed law, view, tape or orientation")
        roles[f"{arm}.realization"] = population["realization_sha256"]
        weights = population["weights"]
        labels = entry["resolved_views"]
        if type(weights) is not dict or type(labels) is not dict or not labels.keys() <= weights.keys():
            raise ValueError("resolved views must belong to the original stopped population")
        total = 0
        by_view = {}
        for occurrence, weight in weights.items():
            pricing.hash_pin(occurrence, "original stopped occurrence")
            total += pricing.natural(weight, "original stopped weight")
            if occurrence in labels:
                view = labels[occurrence]
                pricing.hash_pin(view, "resolved complete terminal view")
                roles[f"{arm}.view.{view}"] = view
                by_view[view] = by_view.get(view, 0) + weight
        if not total:
            raise ValueError("stopped-view population needs positive original total weight")
        totals[arm] = total
        masses[arm] = by_view
        resolved[arm] = sum(by_view.values())
    for role, pin in roles.items():
        pricing.hash_pin(pin, role)
    shared = sum((min(Fraction(weight, totals["real"]), Fraction(masses["ideal"][view], totals["ideal"]))
                  for view, weight in masses["real"].items() if view in masses["ideal"]), Fraction())
    return {"original_weight": totals, "resolved_weight": resolved,
            "common_probability_lower": str(shared), "gap_upper": str(1 - shared)}, roles


def primitive_scope(selection, review, tape):
    current = review["tapes"][tape]
    context = {
        **{name: selection[name] for name in ("profile_sha256", "proof_mode", "proof_sha256", "shared",
                                              "host_law_sha256", "host_policy_sha256", "target",
                                              "tester_cost_qualification_sha256", "population_audit_sha256")},
        **{name: current[name] for name in TAPE if name != "primitive_qualification_sha256"},
        "host_tape_sha256": tape,
        "reviewer_key_sha256": review["primitive_reviewer_key_sha256"],
    }
    if "all_action_support_sha256" in selection:
        context["all_action_support_sha256"] = selection["all_action_support_sha256"]
    return context


def law_scope(tape, arm, request, config, *, all_policy_selection=None):
    context = {"orientation": arm, "host_tape_sha256": tape, "price_request_sha256": request,
               "attachment_sha256": config["partial_packet"][arm]["evidence_sha256"],
               "branch_sha256": config["outer"][arm]["evidence_sha256"]}
    if all_policy_selection is not None:
        context.update({name: all_policy_selection[name] for name in ALL_POLICY_SCOPE})
    return context


def native_cut_probabilities(rates, pricing):
    kinds = (*NATIVE_CUT_KINDS, "other")
    pricing.fields(rates, kinds, "reviewed native cut kind rates")
    probabilities = {kind: pricing.probability(rates[kind], f"reviewed native cut kind {kind}") for kind in kinds}
    if sum(probabilities.values()) != 1:
        raise ValueError("reviewed native cut kind rates must sum exactly to one")
    return probabilities


def check_native_cut_rates(rates, attached, pricing):
    """Check signed rates against the compatible mass in one audited attachment."""
    probabilities = native_cut_probabilities(rates, pricing)
    total = attached.get("original_weight") if isinstance(attached, dict) else None
    if type(total) is not int or total <= 0:
        raise ValueError("reviewed native cut kind rates require positive original attachment weight")
    native = attached.get("native_cut_weights")
    intervals = native.get("kind_intervals") if isinstance(native, dict) else None
    if not isinstance(intervals, dict) or set(intervals) != set(NATIVE_CUT_KINDS):
        raise ValueError("reviewed native cut kind rates require audited native cut kind intervals")
    known = 0
    for kind, interval in intervals.items():
        if not isinstance(interval, dict) or set(interval) != {"lower", "upper"}:
            raise ValueError(f"wrong fields for native cut interval {kind}")
        lower, upper = interval["lower"], interval["upper"]
        if type(lower) is not int or type(upper) is not int or not 0 <= lower <= upper <= total:
            raise ValueError(f"invalid native cut weight interval for {kind}")
        known += lower
    if known > total:
        raise ValueError("replayed native cut kind weights exceed original attachment weight")
    if probabilities["other"] * total > total - known:
        raise ValueError("reviewed native cut kind rate for other exceeds unknown residual weight")
    for kind in NATIVE_CUT_KINDS:
        interval = intervals[kind]
        if not interval["lower"] <= probabilities[kind] * total <= interval["upper"]:
            raise ValueError(f"reviewed native cut kind rate for {kind} is outside its audited weight interval")
    return {kind: str(rate) for kind, rate in probabilities.items()}


def verify_law(document, expected, pricing, *, all_policy=False):
    fields = ("original_conditional_law_sha256", "execution_correspondence_sha256")
    if all_policy:
        fields += (ALL_POLICY_COVERAGE,)
    optional = (NATIVE_CUT_KIND_RATES,) if isinstance(document, dict) and NATIVE_CUT_KIND_RATES in document else ()
    pricing.fields(document, ("format", "context", *fields, *optional), "reviewed original arm law")
    if document["format"] != ARM_LAW or pricing.canonical(document["context"]) != pricing.canonical(expected):
        raise ValueError("reviewed law changes the original arm, host tape, attachment or branch")
    pins = {name: document[name] for name in fields}
    for role, pin in pins.items():
        pricing.hash_pin(pin, role)
    if optional:
        native_cut_probabilities(document[NATIVE_CUT_KIND_RATES], pricing)
    return pins


def lifecycle(witness):
    ready = witness.get("verified_readiness", {})
    retired = witness.get("verified_retirement", {})
    claim = ready.get("lease_claim_sha256")
    if claim is None or claim != retired.get("claim_sha256"):
        raise ValueError("signed release review needs readiness and retirement for the same original lease")
    return {
        "installation_sha256": witness["installation_sha256"],
        "stop_statement_sha256": witness["statement_sha256"],
        "stop_observer_signature_sha256": witness["observer_signature_sha256"],
        "readiness_statement_sha256": ready["statement_sha256"],
        "readiness_observer_signature_sha256": ready["observer_signature_sha256"],
        "lease_claim_sha256": claim,
        "retirement_inventory_sha256": retired["inventory_sha256"],
        "retirement_observer_signature_sha256": retired["observer_signature_sha256"],
    }


def verify_lifecycle(review, witness, pricing):
    original = lifecycle(witness)
    if pricing.canonical(review["lifecycle"]) != pricing.canonical(original):
        raise ValueError("signed release review changes the original verified lifecycle")
    return original
