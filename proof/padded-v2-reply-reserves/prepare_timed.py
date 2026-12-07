"""Prepare protected branch reserves and an unsigned original timing assignment."""
import argparse
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
PREPARE = runpy.run_path(str(HERE / "prepare_branch.py"))["prepare"]
RELEASE = runpy.run_path(str(PROOF / "padded-v2-serial-release-bound/check.py"))
PACKAGE = runpy.run_path(str(PROOF / "padded-v2-route-witness-packager/pack.py"))
PRICING = RELEASE["PRICING"]
EVIDENCE = RELEASE["EVIDENCE"]
TIMING = RELEASE["TIMING"]
FORMAT = "fv-zdr/padded-v2-pre-sign-timed-branch/v1"
CONTEXT = ("profile_sha256", "proof_sha256", "host_law_sha256", "host_policy_sha256",
           "shared", "population_audit_sha256", "all_action_support_sha256")


def selected_scope(directory, context, source):
    PRICING.fields(context, CONTEXT, "original all-action timing context")
    shared = context["shared"]
    PRICING.fields(shared, ("workload_sha256", "roster_sha256", "roster_mass", "workers", "fuel"),
                   "original shared release scope")
    for field, minimum in (("roster_mass", 1), ("workers", 1), ("fuel", 0)):
        PRICING.natural(shared[field], field, minimum)
    PRICING.hash_pin(source, "original timing source")

    def load(pin, label):
        PRICING.hash_pin(pin, label)
        return RELEASE["pinned_json"](directory / pin, pin, label)

    # These two pins identify original repository inputs, not files in the
    # evidence directory. Their full semantic qualification is for release.
    profile = context["profile_sha256"]
    proof = context["proof_sha256"]
    RELEASE["pinned_bytes"](RELEASE["PROFILE"] / "evidence.json", profile, "selected serial profile")
    RELEASE["pinned_bytes"](RELEASE["THEOREMS"]["optional_ticket"] / "evidence.json", proof,
                            "selected original optional-ticket proof")
    law_pin = context["host_law_sha256"]
    tapes = RELEASE["tape_law"](load(law_pin, "original host law"))
    support = {pin for pin, weight in tapes if weight}
    policy_pin = context["host_policy_sha256"]
    policy = load(policy_pin, "original host policy replay")
    roles = RELEASE["POLICY"]["validate"](policy, law_pin, support, PRICING)
    descriptor_pin = context["all_action_support_sha256"]
    registry_context = {key: value for key, value in context.items() if key != "all_action_support_sha256"}
    allowed, allowed_roles = RELEASE["ACTION_SUPPORT"]["load"](
        load(descriptor_pin, "selected legal-action support"), registry_context, PRICING,
        lambda selection: RELEASE["read_signed"](directory, selection),
    )
    roles.update(allowed_roles)
    roles.update({"host_law": law_pin, "host_policy": policy_pin, "all_action_support": descriptor_pin,
                  "original_timing.source_sha256": source, "original_workload": shared["workload_sha256"],
                  "original_roster": shared["roster_sha256"]})
    roles.update({f"original_tape.{pin}": pin for pin, _ in tapes})
    population = context["population_audit_sha256"]
    if population is not None:
        roles["original_population"] = population
    return policy, allowed, support, roles


def prepare(request, evidence_directory):
    """Return prepared protected data. Timing and root qualification remain independent."""
    PRICING.fields(request, ("format", "context", "source_sha256", "branch", "plans", "timing"),
                   "pre-sign timed branch request")
    if request["format"] != FORMAT:
        raise ValueError("unexpected timed branch preparation format")
    context, source = request["context"], request["source_sha256"]
    policy, allowed, support, roles = selected_scope(evidence_directory, context, source)
    branch = request["branch"]
    plans, assignments, nodes = request["plans"], request["timing"], branch["nodes"]
    if any(type(items) is not list for items in (plans, assignments, nodes)) or not len(plans) == len(assignments) == len(nodes):
        raise ValueError("need one eligible-child and timing map per original branch node")
    tape = branch["host_tape_sha256"]
    if tape not in support or branch["orientation"] not in RELEASE["ARMS"]:
        raise ValueError("branch is outside the original positive tape or arm scope")

    blocked, complete_plans, assigned, cache = {}, [], {}, {}
    original_choices = policy["choices"][tape]
    for index, (plan, timing, node) in enumerate(zip(plans, assignments, nodes, strict=True)):
        if type(plan) is not dict or type(timing) is not dict:
            raise ValueError("expected action maps for original eligible children and timing")
        choices = allowed.get(node["public_history_sha256"])
        actionable = choices if node["depth"] and choices is not None else frozenset()
        if plan.keys() != actionable or not timing.keys() <= actionable:
            raise ValueError("timing or child plan names an action outside the exact original qualified scope")
        if node["depth"] and choices is not None:
            if node["actions"].keys() != choices:
                raise ValueError("original branch does not cover the exact legal actions")
            choice = original_choices.get(node["public_history_sha256"])
            if choice is not None and choice not in choices:
                raise ValueError("selected host action is outside the original legal actions")
        selections = {}
        for action, selection in plan.items():
            PRICING.fields(selection, ("eligible_children",), "timed original action preparation")
            data = node["actions"][action]
            PRICING.fields(data, ("left", "right", "joint"), "original timed action")
            for side in ("left", "right"):
                RELEASE["BRANCH"]["outcomes"](data[side], roles, PRICING, True)
            assignment = timing.get(action)
            if action in timing:
                PRICING.fields(assignment, ("left", "right"), "original ordered timing columns")
                assigned[index, action] = assignment

            def native(sample, reply, role_map):
                RELEASE["verify_original_native_timing"](
                    evidence_directory, sample, reply, action, policy, cache, role_map)

            excluded = TIMING["uncertified"](PRICING, assignment, data, roles, native)
            blocked[index, action] = excluded
            selections[action] = {**selection, "blocked_replies": sorted(excluded)}
        complete_plans.append(selections)

    prepared = PREPARE(branch, complete_plans, {view: sorted(actions) for view, actions in allowed.items()},
                       policy["public_replies"])
    output_branch = prepared["branch"]
    branch_pin = PRICING.digest(PRICING.canonical(output_branch))
    if any(branch[key] != output_branch[key] for key in branch if key != "nodes"):
        raise ValueError("prepared branch changed the original branch or root scope")
    for original, proposed in zip(nodes, output_branch["nodes"], strict=True):
        if (any(original[key] != proposed[key] for key in original if key != "actions")
                or original["actions"].keys() != proposed["actions"].keys()):
            raise ValueError("prepared branch changed the original node or action scope")
    for index, action in blocked:
        original = nodes[index]["actions"][action]
        proposed = output_branch["nodes"][index]["actions"][action]
        if any(PRICING.canonical(original[side]) != PRICING.canonical(proposed[side]) for side in ("left", "right")):
            raise ValueError("prepared branch changed the original timed column order or values")

    arm = {"width": branch["width"], "depth": branch["depth"], "roots": [
        {"weight": root["weight"], "reserve": reserve}
        for root, reserve in zip(branch["roots"], prepared["root_reserves"], strict=True)]}
    replayed, replay_roles = RELEASE["BRANCH"]["replay"](
        output_branch, orientation=branch["orientation"], tape_pin=tape, arm=arm,
        attached_roots=[root["attachment_sha256"] for root in branch["roots"]], pricing=PRICING, optional_ticket=True, host_policy=policy, all_actions=allowed,
        timing=lambda index, action, *_: blocked[index, action],
    )
    if replayed["computed_retained_weight"] != prepared["computed_retained_weight"]:
        raise ValueError("prepared weighted reserves differ under the original host replay")
    roles.update(replay_roles)
    for role, pin in roles.items():
        PRICING.hash_pin(pin, role)
    matched = EVIDENCE["matched_files"](evidence_directory, roles)
    action_keys = {scope: TIMING["action_key"](PRICING, branch_pin, *scope) for scope in blocked}
    actions = {action_keys[scope]: sample for scope, sample in assigned.items()}
    exclusions = {action_keys[scope]: sorted(replies) for scope, replies in blocked.items()}
    statement = {"format": TIMING["STATEMENT"], "context": context, "source_sha256": source, "actions": actions}
    return {"prepared": prepared, "branch_sha256": branch_pin, "timing_statement": statement,
            "timing_statement_sha256": PRICING.digest(PRICING.canonical(statement)),
            "statement_coverage": "single_prepared_original_branch",
            "timing_exclusions": exclusions, "matched_evidence": matched,
            "qualification": "protected_preparation_for_independent_timing_and_release_review"}


def publish(request_path, directory, output):
    with EVIDENCE["regular_file"](request_path) as stream:
        request_bytes = stream.read()
    request = json.loads(request_bytes, object_pairs_hook=PRICING.unique)
    report = prepare(request, directory)
    report["request_sha256"] = PRICING.digest(request_bytes)
    with PACKAGE["protected_stage"](output, ".timed-branch-") as stage:
        for digest, value in (
            (report["branch_sha256"], report["prepared"]["branch"]),
            (report["timing_statement_sha256"], report["timing_statement"]),
        ):
            if PACKAGE["store"](stage, PRICING.canonical(value)) != digest:
                raise ValueError("prepared artifact differs from its selected canonical digest")
        return PACKAGE["store"](stage, PRICING.canonical(report))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("request", type=Path)
    parser.add_argument("evidence_directory", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    try:
        print(publish(args.request, args.evidence_directory, args.output))
    except (ValueError, KeyError, IndexError, TypeError, OSError) as exc:
        parser.exit(1, str(exc) + "\n")
