"""Replay the protected post-plan ranks and classifications of a single residual campaign."""

FORMAT = "fv-zdr/padded-v2-residual-campaign/v1"
RANKS = "fv-zdr/padded-v2-residual-ranks/v1"
WORDS = "fv-zdr/padded-v2-residual-rank-words/v1"
CLASSIFICATIONS = "fv-zdr/padded-v2-residual-classifications/v1"
PRECOMMIT_FIELDS = ("campaign_id_sha256", "rank_source_key_sha256", "classifier_key_sha256", "sampling_law_sha256")


def synchronization_registry(document, expected, plans, pricing):
    pricing.fields(document, ("format", "context", "by_tape"), "sampled synchronization registry")
    if (document["format"] != "fv-zdr/padded-v2-sampled-synchronizations/v1"
            or pricing.canonical(document["context"]) != pricing.canonical(expected)):
        raise ValueError("sampled synchronization registry belongs to another original experiment")
    tables = document["by_tape"]
    if type(tables) is not dict or tables.keys() != plans.keys():
        raise ValueError("sampled synchronization registry needs the original positive tapes")
    for tape, assignments in tables.items():
        rows = {row["row_sha256"] for row in plans[tape]["occurrences"]}
        if type(assignments) is not dict or not assignments.keys() <= rows:
            raise ValueError("sampled synchronization registry names an unknown original row")
        for digest in assignments.values():
            pricing.hash_pin(digest, "precommitted synchronization table")
    return tables


def statement(descriptor, expected_key, purpose, scope, table, pricing, read_signed):
    keys = ("statement_sha256", "signature_sha256", "observer_key_sha256")
    pricing.fields(descriptor, keys, "signed campaign statement selection")
    for key in keys:
        pricing.hash_pin(descriptor[key], key)
    if descriptor["observer_key_sha256"] != expected_key:
        raise ValueError("campaign statement uses a different precommitted signing key")
    body = read_signed(descriptor)
    pricing.fields(body, ("format", *scope, table), "signed campaign statement")
    if body["format"] != purpose or any(body[key] != value for key, value in scope.items()):
        raise ValueError("campaign statement changes the signed scope or purpose")
    return body[table]


def replay(descriptor, pin, options, plans, manifest_pin, plan_pin, projection, pricing,
           read_signed, verify_files, select_units, read_words, registry=None, verify_row=None):
    pricing.fields(descriptor, ("format", "ranks", "classifications"), "residual campaign descriptor")
    if descriptor["format"] != FORMAT:
        raise ValueError("unexpected residual campaign format")
    campaign = options["campaign"]
    scope = {"manifest_sha256": manifest_pin, "plan_sha256": plan_pin,
             "campaign_id_sha256": campaign["campaign_id_sha256"]}
    words = campaign.get("rank_encoding") == "uniform_words"
    ranks = statement(descriptor["ranks"], campaign["rank_source_key_sha256"], WORDS if words else RANKS, scope,
                      "word_streams_by_tape" if words else "ranks_by_tape", pricing, read_signed)
    rank_pin = descriptor["ranks"]["statement_sha256"]
    label_scope = {**scope, "rank_statement_sha256": rank_pin, "classifier_sha256": options["classifier_sha256"]}
    labels = statement(descriptor["classifications"], campaign["classifier_key_sha256"], CLASSIFICATIONS,
                       label_scope, "results_by_tape", pricing, read_signed)
    for table in (ranks, labels):
        if not isinstance(table, dict) or table.keys() != plans.keys():
            raise ValueError("campaign must cover exactly the original positive host tape support")

    evidence = {}
    counts = {}
    new_weights = {}
    all_pass = True
    for tape, plan in plans.items():
        if words:
            stream_pin = ranks[tape]
            pricing.hash_pin(stream_pin, "original uniform word stream")
            digits = read_words(stream_pin, plan["unresolved"], plan.get("draws", 0))
        else:
            digits = ranks[tape]
            if type(digits) is not list:
                raise ValueError("campaign requires an ordered list of ranks for each original tape")
        original = select_units(plan, digits)
        outcomes = labels[tape]
        if not isinstance(outcomes, list) or len(outcomes) != len(original):
            raise ValueError("campaign classification count differs from the planned draw count")
        tally = {"pass": 0, "flagged": 0, "unresolved": 0}
        synchronized = set()
        for unit, outcome in zip(original, outcomes, strict=True):
            pricing.fields(outcome, (*unit, "outcome", "evidence_sha256"), "sampled unit classification")
            if any(type(outcome[key]) is not type(value) or outcome[key] != value for key, value in unit.items()):
                raise ValueError("campaign classification belongs to a different sampled unit")
            category = outcome["outcome"]
            if type(category) is not str or category not in tally:
                raise ValueError("unexpected campaign classification")
            proof = outcome["evidence_sha256"]
            pricing.hash_pin(proof, "sampled unit classification evidence")
            evidence[proof] = proof
            row = unit["row_sha256"]
            if registry is not None and category == "pass":
                if registry[tape].get(row) != proof:
                    raise ValueError("sampled pass lacks its precommitted original synchronization table")
                if row not in synchronized:
                    if not verify_row(tape, row, proof, evidence):
                        raise ValueError("sampled pass fails original all-policy synchronization")
                    synchronized.add(row)
            tally[category] += 1
        counts[tape] = tally
        all_pass = all_pass and tally["flagged"] == tally["unresolved"] == 0
        if registry is not None:
            new_weights[tape] = sum(item["weight"] for item in plan["occurrences"]
                                    if item["classification"] == "residual" and item["row_sha256"] in synchronized)
    verify_files(evidence)
    report = {
        **scope, "campaign_sha256": pin, "rank_statement_sha256": rank_pin,
        "classification_statement_sha256": descriptor["classifications"]["statement_sha256"],
        "status": "all_pass" if all_pass else "not_all_pass", "counts_by_tape": counts,
        "qualification": "requires_original_single_campaign_sampling_law_and_classifier_soundness",
    }
    if all_pass:
        # On the all-pass event each planned draw certifies a distinct unit.
        # The decision below depends only on the plan fixed before sampling.
        needs_sampling_law = any(
            plan["population"] - plan["certified_good"] - plan.get("draws", 0) > plan["maximum_allowed_bad"]
            for plan in plans.values())
        report["false_joint_approval_risk_upper"] = (
            str(pricing.probability(options["false_approval_risk"], "campaign risk")) if needs_sampling_law else "0")
        report["approval_basis"] = "qualified_sampling_law" if needs_sampling_law else "original_unit_count"
        report["conditional_application_projection"] = projection
    if registry is not None:
        report["new_synchronized_weight_by_tape"] = new_weights
    return report
