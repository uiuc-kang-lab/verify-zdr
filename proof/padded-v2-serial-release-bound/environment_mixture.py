"""Replay one signed private environment law using the installed V2 release comparisons."""
import argparse
import json
import os
from pathlib import Path
import runpy
import subprocess

HERE = Path(__file__).resolve().parent
RELEASE = runpy.run_path(str(HERE / "check.py"))
PRICING = RELEASE["PRICING"]
SELECTION = "fv-zdr/padded-v2-private-environment-selection/v1"
STATEMENT = "fv-zdr/padded-v2-private-environment-release/v1"
STATEMENT_WITH_HOST_PROGRAM = "fv-zdr/padded-v2-private-environment-release/v2"
LAW = "fv-zdr/padded-v2-private-environment-tapes/v1"
COMPONENT = "fv-zdr/padded-v2-private-environment-component/v1"
SHARED = ("environment_program_sha256", "host_strategy_sha256", "profile_sha256", "installation_sha256",
          "private_tape_law_sha256")
EVIDENCE = ("adaptive_environment_and_vote_sha256", "conditional_joint_laws_sha256",
            "fixed_host_and_simulator_sha256")
PROOF = HERE.parent / "padded-v2-private-environment-mixture/evidence.json"
PROOF_SHA256 = "5476fb191806f23a16a08564393e63bbc6366e9b14cd179069b994e397f6c871"
REACHED = HERE.parent / "padded-v2-reached-environment/evidence.json"
REACHED_SHA256 = "d3784e45655f9a9eb1071070690ca02eb3302d41bf6f4d07b1e56bc8a75fd797"
SOURCE_TRANSFER = HERE.parent / "padded-v2-source-environment-transfer/evidence.json"
SOURCE_TRANSFER_SHA256 = "d35886a37523c04f77343ad8c434431b5eecda6bf04c02bad887c5f378a05ae7"
REAL_TRANSFER = HERE.parent / "padded-v2-representative-real-transfer/evidence.json"
REAL_TRANSFER_SHA256 = "8a37ff4bbb3708bc1a066602cce35a2e89e7dbd3aad50fc8a76983fa44fe0179"


def replay(evidence_directory, expected_selection_sha256):
    def read(pin):
        PRICING.hash_pin(pin, "private environment input")
        return RELEASE["pinned_bytes"](evidence_directory / pin, pin, "private environment input")

    def document(pin):
        return json.loads(read(pin), object_pairs_hook=PRICING.unique)

    descriptor = document(expected_selection_sha256)
    PRICING.fields(descriptor, ("format", "statement_sha256", "signature_sha256", "observer_key_sha256"),
                   "private environment selection")
    if descriptor["format"] != SELECTION:
        raise ValueError("wrong private environment selection format")
    for field in ("statement_sha256", "signature_sha256", "observer_key_sha256"):
        PRICING.hash_pin(descriptor[field], field)
    signer = descriptor["observer_key_sha256"]
    body = RELEASE["read_signed"](evidence_directory, descriptor)
    PRICING.fields(body, ("format", *SHARED, "limit", "target", "original_private_randomness_sha256", "components"),
                   "private environment release")
    if body["format"] not in (STATEMENT, STATEMENT_WITH_HOST_PROGRAM):
        raise ValueError("wrong private environment release format")
    shared = {name: body[name] for name in SHARED}
    limit = body["limit"]
    if limit is not None and (type(limit) is not int or not 0 <= limit < 1 << 64):
        raise ValueError("expected the common installed u64 threshold or null")
    target = PRICING.probability(body["target"], "private environment target")
    for pin in (*shared.values(), body["original_private_randomness_sha256"]):
        read(pin)
    if shared["profile_sha256"] != PRICING.digest((RELEASE["PROFILE"] / "evidence.json").read_bytes()):
        raise ValueError("private environment release changes the selected serial profile")
    law = document(shared["private_tape_law_sha256"])
    PRICING.fields(law, ("format", "environment_program_sha256", "tapes"), "private environment tape law")
    if (law["format"] != LAW or law["environment_program_sha256"] != shared["environment_program_sha256"]
            or type(law["tapes"]) is not list):
        raise ValueError("private tape law changes the original environment")
    tapes = []
    for row in law["tapes"]:
        PRICING.fields(row, ("private_tape_sha256", "weight"), "private tape occurrence")
        tape = row["private_tape_sha256"]
        PRICING.hash_pin(tape, "private environment tape")
        tapes.append((tape, PRICING.natural(row["weight"], "private tape weight")))
    support = {t for t, w in tapes if w}
    components = body["components"]
    if not support or type(components) is not dict or components.keys() != support:
        raise ValueError("private environment components need exact positive original support")
    reports, environments, inputs = {}, {}, {}
    checked_attachments = {}
    representative = runpy.run_path(str(HERE / "representative_environment.py"))
    calculator = runpy.run_path(str(HERE.parent / "padded-v2-private-environment-pricing/compute.py"))
    representatives = {}
    continuation_pricing = None

    def reference(manifest, attachment):
        PRICING.hash_pin(manifest, "conditional release manifest")
        PRICING.hash_pin(attachment, "conditional installed response")
        pair = (manifest, attachment)
        if pair not in checked_attachments:
            policy = document(manifest).get("host_policy_sha256")
            if body["format"] == STATEMENT_WITH_HOST_PROGRAM:
                policy = document(policy).get("policy_sha256")
            if policy != shared["host_strategy_sha256"]:
                raise ValueError("conditional release changes the original host strategy")
            original = RELEASE["replay"](evidence_directory / manifest, manifest, evidence_directory,
                                         installed_response_sha256=attachment)
            if (original["profile_sha256"] != shared["profile_sha256"]
                    or original["verified_release_review"]["observer_key_sha256"] != signer):
                raise ValueError("conditional release changes the original profile or selected reviewer")
            checked_attachments[pair] = original
        return checked_attachments[pair]

    def original_roster(pin, install, selected_limit, environment):
        nonlocal continuation_pricing
        if continuation_pricing is None:
            continuation_pricing = runpy.run_path(str(HERE.parent / "padded-v2-response-continuation-pricing/price.py"))
        population = continuation_pricing["roster"](document(pin), install, selected_limit)
        if population.keys() != {environment}:
            raise ValueError("representative occurrence roster changes the reference environment")
        return population[environment][1]

    vote_modules = None

    def derive_real(real, scope, original, checked, original_gap, simulator_rows, weights):
        nonlocal vote_modules
        if vote_modules is None:
            theorem = RELEASE["pinned_json"](REAL_TRANSFER, REAL_TRANSFER_SHA256, "representative real vote theorem")
            RELEASE["checked_proof"](theorem, "verified")
            vote_modules = (runpy.run_path(str(HERE / "representative_real_votes.py")),
                            runpy.run_path(str(HERE / "representative_bounds.py")))
        votes, bounds = vote_modules
        audit = votes["audit"](real, scope, original, pricing=PRICING, read=read)
        transfer, details = bounds["evaluate"](checked, original_gap, audit, simulator_rows, weights)
        return audit, transfer, details

    source_module = None

    def derive_source(pin, scope, checked, rows, weights):
        nonlocal source_module
        if source_module is None:
            proof = RELEASE["pinned_json"](SOURCE_TRANSFER, SOURCE_TRANSFER_SHA256, "target source comparison theorem")
            RELEASE["checked_proof"](proof, "verified_joined_graph")
            source_module = runpy.run_path(str(HERE / "representative_source.py"))
        return source_module["evaluate"](pin, scope, checked, rows, weights, pricing=PRICING,
                                         read=read, document=document, original_roster=original_roster,
                                         endpoints=calculator["endpoints"])

    for tape, item in components.items():
        read(tape)
        PRICING.fields(item, ("environment_sha256", "qualification_sha256"), "private tape component")
        environment = item["environment_sha256"]
        read(environment)
        environments[tape] = environment
        selected = item["qualification_sha256"]
        if selected is None:
            reports[tape] = None
            continue
        qualifier = document(selected)
        context = {**shared, "limit": limit, "private_tape_sha256": tape, "environment_sha256": environment,
                   "original_private_randomness_sha256": body["original_private_randomness_sha256"]}
        if type(qualifier) is dict and qualifier.get("format") == representative["SELECTION"]:
            reports[tape], provenance = representative["transfer"](
                qualifier, context, signer, pricing=PRICING, read=read, document=document,
                read_signed=lambda descriptor: RELEASE["read_signed"](evidence_directory, descriptor),
                reference=reference, original_roster=original_roster,
                component=calculator["component"], endpoints=calculator["endpoints"], derive_real=derive_real,
                derive_source=derive_source)
            representatives[tape] = provenance
            inputs[tape] = {"qualification_sha256": selected, **provenance}
            continue
        PRICING.fields(qualifier, ("format", "context", "manifest_sha256", "installed_response_sha256", *EVIDENCE),
                       "private environment correspondence")
        if qualifier["format"] != COMPONENT or PRICING.canonical(qualifier["context"]) != PRICING.canonical(context):
            raise ValueError("private environment correspondence changes the tape or common installation")
        for role in EVIDENCE:
            read(qualifier[role])
        manifest = qualifier["manifest_sha256"]
        attachment = qualifier["installed_response_sha256"]
        reports[tape] = reference(manifest, attachment)["installed_response_application"]
        inputs[tape] = {"qualification_sha256": selected, "manifest_sha256": manifest,
                        "installed_response_sha256": attachment}
    proof = RELEASE["pinned_json"](PROOF, PROOF_SHA256, "private environment theorem")
    RELEASE["checked_proof"](proof, "verified_joined_graph")
    result = calculator["aggregate"](tapes, reports, installation_sha256=shared["installation_sha256"], limit=limit,
                                      environment_by_tape=environments, target=target)
    if body["format"] == STATEMENT_WITH_HOST_PROGRAM:
        result["host_strategy_basis"] = "original_adaptive_policy_program"
    if source_module is not None:
        result["representative_source_transfer_proof_sha256"] = SOURCE_TRANSFER_SHA256
    if vote_modules is not None:
        result["representative_real_vote_proof_sha256"] = REAL_TRANSFER_SHA256
    if representatives:
        reached = RELEASE["pinned_json"](REACHED, REACHED_SHA256, "reached environment theorem")
        RELEASE["checked_proof"](reached, "verified_joined_graph")
        result["representative_environment_proof_sha256"] = REACHED_SHA256
        for tape, provenance in representatives.items():
            result["per_private_tape"][tape]["basis"] = provenance["basis"]
    return {**result, **shared, "selection_sha256": expected_selection_sha256,
            "statement_sha256": descriptor["statement_sha256"], "observer_key_sha256": signer,
            "proof_sha256": PROOF_SHA256, "component_inputs": inputs,
            "original_private_randomness_sha256": body["original_private_randomness_sha256"]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence-directory", required=True, type=Path)
    parser.add_argument("--expected-selection-sha256", required=True)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    try:
        result = replay(args.evidence_directory, args.expected_selection_sha256)
        fd = os.open(args.output, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        with os.fdopen(fd, "w") as stream:
            json.dump(result, stream, indent=2, sort_keys=True)
            stream.write("\n")
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as error:
        parser.exit(1, str(error) + "\n")
