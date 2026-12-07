"""Transfer jointly credited original source and simulator occurrences to the target environment."""
from fractions import Fraction


FORMAT = "fv-zdr/padded-v2-representative-target-source/v1"
CALLBACK = "fv-zdr/padded-v2-representative-source-callback/v1"
DEPLOYMENT = "fv-zdr/padded-v2-target-real-to-alternate/v1"


def clean_occurrences(qualification, environment, limit):
    """Read a qualification that the reference installed-response replay already checked."""
    for population in qualification["environments"]:
        if population["environment_sha256"] == environment:
            cutoff = 1 << 64 if limit is None else limit
            clean = set()
            for row in population["rows"]:
                if row["kind"] == "clean":
                    clean.add(row["occurrence_sha256"])
                elif row["kind"] == "response" and "clean_remainder_sha256" in row:
                    if (row["rank"] < cutoff) == row["prepared"]:
                        clean.add(row["occurrence_sha256"])
            return clean
    return set()


def scoped(doc, kind, scope, keys, pricing):
    pricing.fields(doc, ("format", "context", *keys), "target source comparison")
    if doc["format"] != kind or pricing.canonical(doc["context"]) != pricing.canonical(scope):
        raise ValueError("target source comparison changes the selected environment, original law or occurrence")


def signed_rate(value, pricing):
    if type(value) is int and value < 0:
        return -pricing.probability(-value, "target real minus alternate")
    if isinstance(value, str) and value.startswith("-"):
        return -pricing.probability(value[1:], "target real minus alternate")
    return pricing.probability(value, "target real minus alternate")


def evaluate(pin, scope, checked, by_tape, weights, *, pricing, read, document, original_roster, endpoints):
    selection = document(pin)
    scoped(selection, FORMAT, scope, ("tapes",), pricing)
    assignments = selection["tapes"]
    if type(assignments) is not dict or not assignments.keys() <= weights.keys():
        raise ValueError("target source assignments exceed original positive host support")
    install, limit = scope["installation_sha256"], scope["limit"]
    reference = scope["reference_environment_sha256"]
    audit, lower, upper = {}, Fraction(), Fraction()
    for tape, weight in weights.items():
        assignment = assignments.get(tape)
        if assignment is None:
            lower -= weight
            upper += weight
            audit[tape] = {"basis": "unqualified_tape", "interval": endpoints(-1, 1)}
            continue
        reference_row = checked["per_tape"][tape]
        simulator = by_tape[tape]
        if "joint_trial_identity_sha256" not in simulator or "qualification_sha256" not in reference_row:
            raise ValueError("target source comparison requires the original installed trial law and qualification")
        pricing.fields(assignment, ("source_joint_law_sha256", "deployed_real_comparison_sha256", "source_callbacks"),
                       "target source tape")
        read(assignment["source_joint_law_sha256"])
        tape_scope = {**scope, "host_tape_sha256": tape, "original_law_sha256": simulator["original_law_sha256"],
                      "joint_trial_identity_sha256": simulator["joint_trial_identity_sha256"],
                      "qualification_sha256": reference_row["qualification_sha256"],
                      "source_joint_law_sha256": assignment["source_joint_law_sha256"]}
        register = original_roster(tape_scope["original_law_sha256"], install, limit, reference)
        deployed = document(assignment["deployed_real_comparison_sha256"])
        scoped(deployed, DEPLOYMENT, tape_scope, ("target_real_law_sha256", "target_alternate_law_sha256",
               "stopped_comparison_evidence_sha256", "lower", "upper"), pricing)
        for name in ("target_real_law_sha256", "target_alternate_law_sha256", "stopped_comparison_evidence_sha256"):
            read(deployed[name])
        low, high = (signed_rate(deployed[key], pricing) for key in ("lower", "upper"))
        if low > high:
            raise ValueError("target real-to-alternate bounds are reversed")
        labels = assignment["source_callbacks"]
        if type(labels) is not dict or not labels.keys() <= register.keys():
            raise ValueError("target source callbacks require original occurrence identities")
        for occurrence, evidence in labels.items():
            proof = document(evidence)
            scoped(proof, CALLBACK, {**tape_scope, "occurrence_sha256": occurrence},
                   ("reached_source_callbacks_sha256", "source_callback_agreement_sha256"), pricing)
            read(proof["reached_source_callbacks_sha256"])
            read(proof["source_callback_agreement_sha256"])
        clean = clean_occurrences(document(tape_scope["qualification_sha256"]), reference, limit)
        credited = labels.keys() & simulator["callback_equivalences"].keys() & clean
        mass = sum(register.values())
        retained = sum(register[i] for i in credited)
        loss = Fraction(mass - retained, mass)
        lo, hi = max(-1, low - loss), min(1, high + loss)
        audit[tape] = {"original_weight": mass, "jointly_credited_weight": retained,
                       "source_simulator_gap_upper": str(loss), "real_minus_alternate": endpoints(low, high),
                       "interval": endpoints(lo, hi), "source_joint_law_sha256": assignment["source_joint_law_sha256"],
                       "deployed_real_comparison_sha256": assignment["deployed_real_comparison_sha256"]}
        lower += weight * lo
        upper += weight * hi
    total = sum(weights.values())
    result = (lower / total, upper / total)
    return result, {"comparison_sha256": pin, "by_host_tape": audit, "original_weighted_interval": endpoints(*result)}
