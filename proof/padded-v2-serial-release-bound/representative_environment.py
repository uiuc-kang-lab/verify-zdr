"""Replay one reviewer-qualified transfer from a checked reference environment."""

from fractions import Fraction


SELECTION = "fv-zdr/padded-v2-private-environment-representative-selection/v1"
STATEMENT = "fv-zdr/padded-v2-private-environment-representative/v1"
STATEMENT_WITH_SOURCE = "fv-zdr/padded-v2-private-environment-representative/v2"
TRIALS = "fv-zdr/padded-v2-private-environment-common-trials/v1"
CALLBACK = "fv-zdr/padded-v2-private-environment-reached-callback/v1"
REAL = "fv-zdr/padded-v2-private-environment-real-transfer/v1"
REFERENCE = ("reference_environment_sha256", "reference_manifest_sha256", "reference_installed_response_sha256",
             "conditional_host_law_sha256", "terminal_test_sha256")
EVIDENCE = ("adaptive_environment_and_vote_sha256", "conditional_joint_laws_sha256",
            "fixed_host_and_simulator_sha256")


def transfer(descriptor, target_context, reviewer, *, pricing, read, document, read_signed, reference,
             original_roster, component, endpoints, derive_real=None, derive_source=None):
    """Replay the selected comparisons on the original host and trial weights."""
    pricing.fields(descriptor, ("format", "statement_sha256", "signature_sha256", "observer_key_sha256"),
                   "representative environment selection")
    if descriptor["format"] != SELECTION or descriptor["observer_key_sha256"] != reviewer:
        raise ValueError("representative environment needs the selected release reviewer")
    signed = read_signed(descriptor)
    if type(signed) is not dict:
        raise ValueError("expected a signed representative environment object")
    fields = ("format", "context", "common_joint_trials_sha256", "callback_equivalences", *EVIDENCE)
    if signed.get("format") == STATEMENT:
        fields += ("real_arm_transfer_sha256",)
    elif signed.get("format") == STATEMENT_WITH_SOURCE:
        fields += ("target_source_comparison_sha256",)
        if "real_arm_transfer_sha256" in signed:
            fields += ("real_arm_transfer_sha256",)
    else:
        raise ValueError("wrong representative environment format")
    pricing.fields(signed, fields, "representative environment")
    context = signed["context"]
    pricing.fields(context, (*target_context, *REFERENCE), "representative environment context")
    if pricing.canonical({name: context[name] for name in target_context}) != pricing.canonical(target_context):
        raise ValueError("representative environment changes the original owner, tape or installation")
    for name in REFERENCE:
        pricing.hash_pin(context[name], name)
    ref_environment = context["reference_environment_sha256"]
    target_environment = context["environment_sha256"]
    if ref_environment == target_environment:
        raise ValueError("representative transfer needs distinct environment identities")
    read(ref_environment)
    for name in EVIDENCE:
        read(signed[name])

    manifest = context["reference_manifest_sha256"]
    attachment = context["reference_installed_response_sha256"]
    original = reference(manifest, attachment)
    checked = original["installed_response_application"]
    law = context["conditional_host_law_sha256"]
    if original["host_law_sha256"] != law:
        raise ValueError("representative transfer changes the original conditional host law")
    if (checked["terminal_test_sha256"] != context["terminal_test_sha256"]
            or checked["selection_sha256"] != attachment):
        raise ValueError("representative transfer changes the selected reference attachment or test")
    install, limit = (context[name] for name in ("installation_sha256", "limit"))
    basis, low, high = component(checked, install, limit, ref_environment)

    weights = {}
    for row in original["original_host_tapes"]:
        tape, weight = row["tape_sha256"], row["weight"]
        if weight:
            weights[tape] = weights.get(tape, 0) + weight
    if not weights:
        raise ValueError("representative transfer requires positive original host support")
    joint_pin = signed["common_joint_trials_sha256"]
    joint = document(joint_pin)
    pricing.fields(joint, ("format", "context", "tapes"), "common representative trial law")
    if (joint["format"] != TRIALS or pricing.canonical(joint["context"]) != pricing.canonical(context)
            or type(joint["tapes"]) is not dict or joint["tapes"].keys() != weights.keys()):
        raise ValueError("common trial law changes the representative pair or original host support")
    labels = signed["callback_equivalences"]
    if type(labels) is not dict or not labels.keys() <= weights.keys():
        raise ValueError("callback equivalence changes the original positive host support")
    full_scope = {**context, "common_joint_trials_sha256": joint_pin}
    host_total = sum(weights.values())
    simulator = Fraction()
    by_tape = {}
    for tape, weight in weights.items():
        picked = joint["tapes"][tape]
        if picked is None:
            if tape in labels:
                raise ValueError("callback equivalence requires a qualified original trial law")
            simulator += weight
            by_tape[tape] = {"original_host_weight": weight, "unresolved_simulator_gap_upper": "1",
                             "basis": "unqualified_original_trial_law"}
            continue
        pricing.fields(picked, ("original_law_sha256", "joint_trial_identity_sha256"),
                       "representative original trial law")
        roster_pin = picked["original_law_sha256"]
        ref = checked["per_tape"][tape]
        if ref.get("original_law_sha256") != roster_pin:
            raise ValueError("representative trial law changes the original reference occurrence roster")
        read(picked["joint_trial_identity_sha256"])
        roster = original_roster(roster_pin, install, limit, ref_environment)
        tape_scope = {**full_scope, "host_tape_sha256": tape, "original_law_sha256": roster_pin,
                      "joint_trial_identity_sha256": picked["joint_trial_identity_sha256"]}
        qualified, credited = callback_mass(labels.get(tape, []), roster, tape_scope, pricing, read, document)
        mass = sum(roster.values())
        unresolved = Fraction(mass - credited, mass)
        simulator += weight * unresolved
        by_tape[tape] = {"original_host_weight": weight, **picked, "original_trial_weight": mass,
                         "qualified_trial_weight": credited, "unresolved_trial_weight": mass - credited,
                         "unresolved_simulator_gap_upper": str(unresolved), "callback_equivalences": qualified}
    simulator /= host_total

    derived = {}
    transferred = (-1, 1)
    transfer_basis = "reviewer_qualified_reached_environment_transfer"
    if "real_arm_transfer_sha256" in signed:
        real_pin = signed["real_arm_transfer_sha256"]
        real = document(real_pin)
        if type(real) is not dict:
            raise ValueError("expected a representative real-arm transfer object")
        if real.get("format") == REAL:
            pricing.fields(real, ("format", "context", "real_arm_gap_upper", "real_arm_evidence_sha256"),
                           "reviewer-qualified real arm transfer")
            if pricing.canonical(real["context"]) != pricing.canonical(full_scope):
                raise ValueError("real-arm transfer changes the original representative scope")
            read(real["real_arm_evidence_sha256"])
            real_upper = pricing.probability(real["real_arm_gap_upper"], "representative real arm transfer")
            transferred = max(-1, low - real_upper - simulator), min(1, high + real_upper + simulator)
        elif derive_real is not None:
            audit, transferred, composition = derive_real(real, full_scope, original, checked, (low, high), by_tape, weights)
            real_upper = Fraction(audit["symmetric_gap_upper"])
            if "reviewed_real_gap_upper" in audit:
                real_upper = min(real_upper, Fraction(audit["reviewed_real_gap_upper"]))
            derived = {"deployed_real_vote_audit": audit, "directed_vote_composition": composition}
        else:
            raise ValueError("unsupported representative real-arm transfer format")
        derived.update(real_arm_transfer_sha256=real_pin, real_arm_gap_upper=str(real_upper))
    if "target_source_comparison_sha256" in signed:
        if derive_source is None:
            raise ValueError("target source comparison requires its proof checker")
        directed, source = derive_source(signed["target_source_comparison_sha256"], full_scope, checked, by_tape, weights)
        transferred = max(transferred[0], directed[0]), min(transferred[1], directed[1])
        if transferred[0] > transferred[1]:
            raise ValueError("target source and real transfer intervals are inconsistent")
        derived["target_source_comparison"] = source
        transfer_basis = "reviewer_qualified_target_source_comparison"
    result = {**{name: checked[name] for name in ("scope", "status", "installation_sha256", "limit")},
              "environment_sha256": target_environment,
              "original_weighted_gap_upper": str(max(-transferred[0], transferred[1])),
              "original_weighted_real_minus_installed": endpoints(*transferred)}
    provenance = {
        "basis": transfer_basis,
        "statement_sha256": descriptor["statement_sha256"],
        **{name: context[name] for name in REFERENCE},
        "reference_interval_basis": basis,
        "reference_real_minus_installed": endpoints(low, high),
        "common_joint_trials_sha256": joint_pin,
        "unresolved_simulator_gap_upper": str(simulator),
        "transferred_real_minus_installed": endpoints(*transferred),
        "original_host_tape_mass": host_total,
        "by_host_tape": by_tape,
        "evidence": {name: signed[name] for name in EVIDENCE}, **derived,
    }
    return result, provenance


def callback_mass(labels, roster, scope, pricing, read, document):
    if type(labels) is not list:
        raise ValueError("expected ordered sparse response-callback equivalences")
    qualified = {}
    mass = 0
    for row in labels:
        pricing.fields(row, ("occurrence_sha256", "equivalence_sha256"), "reached callback equivalence")
        occurrence = row["occurrence_sha256"]
        pricing.hash_pin(occurrence, "original representative occurrence")
        if occurrence in qualified or occurrence not in roster:
            raise ValueError("duplicate or unknown representative original occurrence")
        pin = row["equivalence_sha256"]
        evidence = document(pin)
        pricing.fields(evidence, ("format", "context", "reached_simulator_callbacks_sha256",
                                  "reference_target_callback_agreement_sha256"), "scoped callback equivalence")
        if (evidence["format"] != CALLBACK or pricing.canonical(evidence["context"]) !=
                pricing.canonical({**scope, "occurrence_sha256": occurrence})):
            raise ValueError("callback equivalence changes the original pair, tape or occurrence")
        for name in ("reached_simulator_callbacks_sha256", "reference_target_callback_agreement_sha256"):
            read(evidence[name])
        qualified[occurrence] = pin
        mass += roster[occurrence]
    return qualified, mass
