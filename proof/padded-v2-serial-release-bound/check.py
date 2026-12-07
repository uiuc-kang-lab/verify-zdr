"""Replay the selected serial V2 bound over its original weighted host tapes."""
import argparse
from fractions import Fraction
import json
from math import lcm
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
FORMAT = "fv-zdr/padded-v2-serial-release-bound/v1"
LAW_FORMAT = "fv-zdr/padded-v2-original-host-tapes/v1"
COST_SELECTION = "fv-zdr/padded-v2-tester-cost-selection/v1"
COST_ENDORSEMENT = "fv-zdr/padded-v2-tester-cost-endorsement/v1"
PROFILE = PROOF / "padded-v2-serial-profile"
THEOREM = PROOF / "padded-v2-serial-direct-host-mixture"
THEOREMS = {
    "direct_return": THEOREM,
    "early_terminal": PROOF / "padded-v2-serial-terminal-host-mixture",
    "optional_ticket": PROOF / "padded-v2-optional-ticket-host-mixture",
}
OPTIONAL_CREDIT = PROOF / "padded-v2-optional-pair-credit/evidence.json"
OPTIONAL_CREDIT_SHA256 = "8d019fa1a1094c3ae29be7c25583d11803ea0150b223f494390505004014be8e"
OPTIONAL_ACTION = PROOF / "padded-v2-optional-action-minimum/evidence.json"
OPTIONAL_ACTION_SHA256 = "93374eac3397fa6cfc3a1fc62d03fba5322f6657455cffddbc5b1e34f1125ff4"
ALL_POLICY_ACTION = PROOF / "padded-v2-all-policy-action-certification/evidence.json"
ALL_POLICY_ACTION_SHA256 = "018c9f4a4af96addaed62aa220242402df809277d9ff6c746edcd5783016839a"
ALL_POLICY_APPLICATION = PROOF / "padded-v2-all-policy-optional-application/evidence.json"
ALL_POLICY_APPLICATION_SHA256 = "10fb2237e73e9a9a073b7273d7f57c9cba1cd28fc8d1c2f19a57b143b649e7e0"
MIDDLE_VOTE_PROOF = PROOF / "padded-v2-middle-vote-intervals/evidence.json"
MIDDLE_VOTE_SHA256 = "9525fce1b6022dcef9cfa16772ceeb588874908e391036014773dc46c8899acb"
CONTINUATION_PROOF = PROOF / "padded-v2-response-continuation/evidence.json"
CONTINUATION_SHA256 = "1b81c35b20ef355ec8f605542fa6707357e79ea9c7f5665009acb08f24fd925b"
PARTIAL_VIEW_LAWS = PROOF / "padded-v2-partial-view-laws/evidence.json"
PARTIAL_VIEW_LAWS_SHA256 = "76534ad5ffa0fa0623a72f343388204ad722c6fbb192d199a4b9383e0ef8e4fc"
ALL_JOURNAL_TESTS = PROOF / "padded-v2-all-test-journal-application/evidence.json"
ALL_JOURNAL_TESTS_SHA256 = "66c9c6be8839d9d4df0a8ccb9a3145194470784e22627fb5086694bc85bb6228"
PACKET_VIEW_DISTANCE = PROOF / "padded-v2-original-packet-view-distance/evidence.json"
PACKET_VIEW_DISTANCE_SHA256 = "27f8290ed6cb316869b409ce719ff6c2a9d8ac3eac50830657c4683f74a39a9a"
VIEW_DISTANCE = PROOF / "padded-v2-terminal-view-distance/evidence.json"
VIEW_DISTANCE_SHA256 = "1d53222225ec3fe38b882de4ba9aa918e662e3dc38fcbdca12c90bc58b54221b"
SAME_ROW_BALLOT = PROOF / "padded-v2-same-row-ballot-bound/evidence.json"
SAME_ROW_BALLOT_SHA256 = "715647c6fa5dd92da57b6b1c0df39c5b803a933154bdfc9c07c7a6a114a37001"
ALL_POLICY_SAME_ROW = PROOF / "padded-v2-all-policy-same-row-ballots/evidence.json"
ALL_POLICY_SAME_ROW_SHA256 = "1b6570577f7dabcf65dec6e69ab92c567c93a397f83638205f4122202e8f3cfe"
CLIPPED_TAPE_ALLOWANCES = PROOF / "padded-v2-clipped-tape-allowances/evidence.json"
CLIPPED_TAPE_ALLOWANCES_SHA256 = "614fc1f994f50afe0df416d3949a301d9a2770190780b1be92277af8f701c0bd"
MODELED_BALLOT_SOURCE = PROOF / "padded-v2-modeled-ballot-source/evidence.json"
MODELED_BALLOT_SOURCE_SHA256 = "78c9b68d6e5da05bda600fba7773a89577d9d9af7d7ba94d69911b40a9e64d93"
TERMINAL_TRACE_PROOF = PROOF / "padded-v2-deterministic-terminal-trace/evidence.json"
TERMINAL_TRACE_PROOF_SHA256 = "97a1d80912c3b9d1855d9e02de7c178c52bca047aaef92ed37374493dcaa5aae"
SYNCHRONIZED_BALLOTS = PROOF / "padded-v2-synchronized-ballots/evidence.json"
SYNCHRONIZED_BALLOTS_SHA256 = "3dfc545016417ef545c909409dad78cf2cab277653057d6a462fdda4b5d2cef0"
FULL_HISTORY_PACKET = PROOF / "padded-v2-full-history-packet-bound/evidence.json"
FULL_HISTORY_PACKET_SHA256 = "f4020c9af9d94aaf4d7720130a9b5f883e88fdb81237aaa1793d3d7b2033d977"
NATIVE_CUT_WEIGHT = PROOF / "padded-v2-native-cut-weight/evidence.json"
NATIVE_CUT_WEIGHT_SHA256 = "c39c18f309e21c9905bc743555beba1edee8298e0b95c11d9dcad94b9a5d1bdd"
GRAPH_HISTORIES_PROOF = PROOF / "padded-v2-execution-graph-histories/evidence.json"
GRAPH_HISTORIES_SHA256 = "9d0b04dbb036d13917f07391ab0b561fc3ba0419d575ec212fb2c94a3141c9e5"
KERNEL_ROSTER_PROOF = PROOF / "padded-v2-kernel-roster-bounds/evidence.json"
KERNEL_ROSTER_SHA256 = "06206623e5579a668e06124f32d1645f5bac13ef0f75955efc53d99243517ac8"
PARTIAL_KERNEL_PROOF = PROOF / "padded-v2-partial-execution-kernels/evidence.json"
PARTIAL_KERNEL_SHA256 = "b38cb2c94635483d8cfb2b613c4bf9e90a617c256fa3f9c15175914589308e3a"
KERNEL_GRAPH_PROOF = PROOF / "padded-v2-execution-kernel-graph/evidence.json"
KERNEL_GRAPH_SHA256 = "18c2d8b7c78431155f451b7b8fe10987bee634806db1d0a1b778d1a9b8a01a0b"
KERNEL_OVERLAP_PROOF = PROOF / "padded-v2-execution-kernel-overlap/evidence.json"
KERNEL_OVERLAP_SHA256 = "19fded7e7c08a12afe402240da03cdfe057b3aad849ec08376e2621ff9647c78"
EXECUTION_TRANSFER_PROOF = PROOF / "padded-v2-execution-law-transfer/evidence.json"
EXECUTION_TRANSFER_SHA256 = "c206a40744dda9113008be91d85aca3fb32177340ec961f41825b8710fc6b671"
HOST_LAW_INTERVALS_PROOF = PROOF / "padded-v2-host-law-intervals/evidence.json"
HOST_LAW_INTERVALS_SHA256 = "3537c2986fb1b5675ed32d1d78ed882ac73a8f697bd8ffb67a76f624d316ffc6"
WEIGHTED_HEADROOM_PROOF = PROOF / "padded-v2-weighted-packet-headroom/evidence.json"
WEIGHTED_HEADROOM_SHA256 = "245cb8c7b5017a659601a8f4b838ab2490ef494853b968188d808d8f2d34c8c2"
PACKET_HEADROOM_PROOF = PROOF / "padded-v2-packet-headroom/evidence.json"
PACKET_HEADROOM_SHA256 = "fb38d31587cd5f0e36dc570229ebe90ae043be2c9c2e6322c8df5d01a9d2f0d5"
PACKET_SAMPLING_PROOFS = (
    ("padded-v2-policy-disagreement-envelope", "verified_joined_graph",
     "7a10c6d03fc658493ad8f1ab3fc0a84b2425acea72dbfc5e1f7b2c60e0e7f7b5"),
    ("padded-v2-residual-sampling", "verified",
     "42d939ece3258f24c74e606554c577c633b10c6b89845e386942a7c4747a3ac1"),
    ("padded-v2-residual-probability-brackets", "verified",
     "6bb9a074878b29f960ade379a639e2ae5f4ec54bff4b8dcb42cc285847640d09"),
)
AUDITED_EXTERIOR_PROOF = PROOF / "padded-v2-audited-exterior/evidence.json"
AUDITED_EXTERIOR_SHA256 = "ce29f24344e5430b576ff0f8e72d5b3fb4f4ba847b63595a28d4486b5a59095b"
BRANCH_RESERVE_READOUT = PROOF / "padded-v2-branch-reserve-optimum/evidence.json"
BRANCH_RESERVE_READOUT_SHA256 = "98638c737ac0a5252e8a154538dd876d38a876b371039414c2319d3d292bca81"
OCCURRENCE_TIMING_PROOF = PROOF / "padded-v2-occurrence-timing-coupling/evidence.json"
OCCURRENCE_TIMING_SHA256 = "da3cc17404257bbca4697a50c884a5b6eadba2a7b42043cc05d7f5d0b89310e6"
DISTINCT_PASS_PROOF = PROOF / "padded-v2-distinct-pass-credit/evidence.json"
DISTINCT_PASS_SHA256 = "641b1bfa234a3d2cf7a66693181ffabb44ace4e26744d74134137be999e7a6bd"
CAMPAIGN_DRAW_PROOFS = (
    ("padded-v2-residual-draws", "verified",
     "37dbc666d2882ff708e0deff93ed6e87613246ac3cb06d9512188dc439ffe3f3"),
    ("padded-v2-residual-occurrence-map", "verified",
     "deb99f6ec879d5ed41d35d60849da3163c961c67af931d3bc9bfba6e5feeb070"),
)
UNIFORM_SINGLETON_MIDDLE = PROOF / "padded-v2-uniform-singleton-middle/evidence.json"
UNIFORM_SINGLETON_MIDDLE_SHA256 = "68ab220ecfb2f22285b9e4ba488bd374d1d3d8fa36b9ca4a5fb7c17ffcbd8ed9"
OPTIONAL_UNIFORM = PROOF / "padded-v2-optional-ticket-uniform/evidence.json"
OPTIONAL_UNIFORM_SHA256 = "14a371c9e725d0ef0afd004cb92f1cb1c9826eebd4f03068e248eda5f8d834ae"
OPTIONAL_SELECTED = PROOF / "padded-v2-selected-release-soundness/evidence.json"
OPTIONAL_SELECTED_SHA256 = "f6e207ff7a0b16962c29d66a1aa1e5d72b42bef80f118bf9f2e63b211809524d"
OPTIONAL_BRACKET = PROOF / "padded-v2-source-bracket-credit/evidence.json"
OPTIONAL_BRACKET_SHA256 = "d5b1f723536d5db028bfc53d2199d36896adaff9945697d8f546e0683451d682"
EVIDENCE = runpy.run_path(str(PROOF / "padded-v2-pricing-evidence/check.py"))
PRICING = EVIDENCE["pricing_module"]()
AUDIT = runpy.run_path(str(HERE / "attachment_audit.py"))
BRANCH = runpy.run_path(str(HERE / "branch_audit.py"))
POLICY = runpy.run_path(str(HERE / "policy_audit.py"))
TIMING = runpy.run_path(str(HERE / "timing_audit.py"))
NATIVE_TIMING = runpy.run_path(str(HERE / "native_return_timing.py"))
SIGNED = runpy.run_path(str(HERE / "signed_input.py"))
TESTER_COST = runpy.run_path(str(HERE / "tester_cost.py"))
REVIEW = runpy.run_path(str(HERE / "release_review.py"))
PRIMITIVE_REVIEW = runpy.run_path(str(HERE / "primitive_audit.py"))
ACTION_SUPPORT = runpy.run_path(str(HERE / "action_support.py"))
ROOT_AUDIT = runpy.run_path(str(HERE / "root_audit.py"))
PACKET_BALLOT = runpy.run_path(str(HERE / "packet_ballot_audit.py"))
PACKET_CAMPAIGN = runpy.run_path(str(HERE / "packet_campaign.py"))
TERMINAL_TRACE = runpy.run_path(str(HERE / "terminal_trace.py"))
ARMS = ("real", "ideal")


def pinned_bytes(path, expected, label, limit=None):
    PRICING.hash_pin(expected, label)
    with EVIDENCE["regular_file"](path) as stream:
        raw = stream.read() if limit is None else stream.read(limit + 1)
    if (limit is not None and len(raw) > limit) or PRICING.digest(raw) != expected:
        raise ValueError(f"{label} differs from its selected SHA-256")
    return raw


def pinned_json(path, expected, label, limit=None):
    raw = pinned_bytes(path, expected, label, limit)
    return json.loads(raw, object_pairs_hook=PRICING.unique)


def read_signed(directory, selection):
    return SIGNED["read"](selection,
        lambda digest, limit=None: pinned_bytes(directory / digest, digest, "independently selected signed input", limit),
        lambda raw: json.loads(raw, object_pairs_hook=PRICING.unique))


def check_proof_group(receipts):
    sources = {}
    for theorem, count_field in receipts:
        if theorem["strict_flags"] != ["--no-cheating", "--compile"] or theorem[count_field] <= 0:
            raise ValueError("the selected proof lacks a strict verification receipt")
        for name, digest in theorem["inputs_sha256"].items():
            path = Path(name)
            if path.is_absolute() or ".." in path.parts:
                raise ValueError("invalid proof source path")
            if sources.setdefault(path, digest) != digest:
                raise ValueError(f"the selected proofs require conflicting source hashes: {name}")
    for path, digest in sources.items():
        if PRICING.digest((ROOT / path).read_bytes()) != digest:
            raise ValueError(f"the selected proof source changed: {path}")


def checked_proof(theorem, count_field):
    check_proof_group([(theorem, count_field)])


def qualified_sources(profile_pin, theorem_pin, proof_mode):
    profile = pinned_json(PROFILE / "evidence.json", profile_pin, "serial profile")
    if profile != runpy.run_path(str(PROFILE / "check.py"))["select"]():
        raise ValueError("the serial profile does not replay")
    theorem_dir = THEOREMS[proof_mode]
    theorem = pinned_json(theorem_dir / "evidence.json", theorem_pin, "serial host-mixture proof")
    receipts = [(theorem, "verified_joined_graph")]
    if proof_mode == "optional_ticket":
        for path, digest, label, field in (
            (OPTIONAL_CREDIT, OPTIONAL_CREDIT_SHA256, "original optional compact credit proof", "verified"),
            (OPTIONAL_ACTION, OPTIONAL_ACTION_SHA256, "original optional compact action proof", "verified"),
            (OPTIONAL_UNIFORM, OPTIONAL_UNIFORM_SHA256, "optional uniform and compact cost proof", "verified_joined_graph"),
            (OPTIONAL_SELECTED, OPTIONAL_SELECTED_SHA256, "original attachment cost proof", "verified_joined_graph"),
            (OPTIONAL_BRACKET, OPTIONAL_BRACKET_SHA256, "source-qualified timing credit proof", "verified_joined_graph"),
        ):
            receipts.append((pinned_json(path, digest, label), field))
    check_proof_group(receipts)
    return profile["selected_fixed_profile"]


def tape_law(document):
    PRICING.fields(document, ("format", "tapes"), "original host law")
    if document["format"] != LAW_FORMAT or type(document["tapes"]) is not list:
        raise ValueError("unexpected original host law")
    tapes = []
    for row in document["tapes"]:
        PRICING.fields(row, ("tape_sha256", "weight"), "original tape row")
        pin = row["tape_sha256"]
        PRICING.hash_pin(pin, "original host tape")
        tapes.append((pin, PRICING.natural(row["weight"], "original host weight")))
    if sum(weight for _, weight in tapes) == 0:
        raise ValueError("the original host law has zero total weight")
    return tapes


def requests_for_support(entries, tapes):
    if type(entries) is not dict:
        raise ValueError("expected a price request for each supported original tape")
    support = {pin for pin, weight in tapes if weight > 0}
    if entries.keys() != support:
        raise ValueError("price requests must match the exact positive-weight original tape support")
    for digest in entries.values():
        PRICING.hash_pin(digest, "conditional price request")
    return entries


def replay_native_cut(directory, scope, cut, source):
    request = {"scope": scope, "typed_cut_sha256": cut, "native_replay_sha256": source}
    result = subprocess.run([sys.executable, "-B", HERE / "native_cut_replay.py", directory],
                            input=PRICING.canonical(request), capture_output=True)
    if result.returncode:
        raise ValueError(result.stderr.decode(errors="replace").strip())
    return json.loads(result.stdout)


def cost_selection(directory, pin, tapes):
    selection = pinned_json(directory / pin, pin, "tester cost selection")
    PRICING.fields(selection, ("format", "statement_sha256", "signature_sha256", "observer_key_sha256"),
                   "tester cost selection")
    if selection["format"] != COST_SELECTION:
        raise ValueError("unexpected tester cost selection")
    roles = {f"tester_cost.{field}": selection[field] for field in selection if field != "format"}
    for role, digest in roles.items():
        PRICING.hash_pin(digest, role)
    body = read_signed(directory, selection)
    PRICING.fields(body, ("format", "time_unit", "costs"), "signed tester cost assignment")
    if body["format"] != COST_ENDORSEMENT or type(body["costs"]) is not dict or body["costs"].keys() != tapes.keys():
        raise ValueError("signed tester costs must match the exact positive-weight original tape support")
    if type(body["time_unit"]) is not str or not body["time_unit"].strip():
        raise ValueError("signed tester costs need a common cost unit")
    for tape, digest in body["costs"].items():
        PRICING.hash_pin(digest, "original tape tester costs")
        roles[f"tester_cost.tape.{tape}"] = digest
    return body["costs"], body["time_unit"], {"tester_cost_selection": pin, **roles}


def verify_original_native_timing(directory, sample, reply, action, policy, cache, roles):
    pin = sample["native_return_sha256"]
    PRICING.hash_pin(pin, "original native timing replay request")
    roles[f"original_timing.native_return.{pin}"] = pin
    if pin not in cache:
        result = subprocess.run([sys.executable, "-B", HERE / "native_return_timing.py", directory, pin],
                                capture_output=True)
        if result.returncode:
            raise ValueError(result.stderr.decode(errors="replace").strip())
        cache[pin] = json.loads(result.stdout)
    native = cache[pin]
    if any(sample[key] != native[key] for key in TIMING["SAMPLE_FIELDS"]):
        raise ValueError("signed ticket bracket differs from the original native observation")
    if native["done_reply_sha256"] != reply or policy["public_replies"].get(reply) != native["public_sha256"]:
        raise ValueError("native timing names a different complete reply or its public projection")
    selected = pinned_json(directory / action, action, "selected native packet action")
    PRICING.fields(selected, ("format", "ticket", "signal_hex"), "selected packet receive action")
    signal = selected["signal_hex"]
    if (selected["format"] != NATIVE_TIMING["ACTION"] or type(signal) is not str
            or re.fullmatch(r"(?:[0-9a-f]{2})*", signal) is None
            or PRICING.digest(PRICING.canonical(selected)) != action
            or PRICING.canonical(selected["ticket"]) != PRICING.canonical(native["ticket"])):
        raise ValueError("selected action differs from the original native receive ticket")


def check_native_graph_scope(directory, endorsement, descriptor_pin, expected):
    # The same hash-selected descriptor and route were authenticated by
    # verify_original_native_timing before examining this scope endorsement.
    descriptor = pinned_json(directory / descriptor_pin, descriptor_pin, "native graph return descriptor", 65_536)
    route_pin = descriptor["route_witness_sha256"]
    route = pinned_json(directory / route_pin, route_pin, "native graph return route", 65_536)
    if endorsement["observer_key_sha256"] != route["files"]["observer_key"]:
        raise ValueError("native graph edge endorsement uses a different route observer key")
    signed = read_signed(directory, endorsement)
    if PRICING.canonical(signed) != PRICING.canonical(expected):
        raise ValueError("native return endorsement names a different graph edge or observation")


def terminal_test_cases(directory, test, test_cache):
    if test not in test_cache:
        document = pinned_json(directory / test, test, "selected finite terminal test")
        test_cache[test] = PACKET_BALLOT["test_cases"](document, PRICING)
    return test_cache[test]


def replay_terminal_pair(directory, tape, row, pair, policy, test_cache, roles, trace_scope=None,
                         *, full_journals=None):
    test = policy["terminal_test_sha256"]
    votes = []
    for arm in ARMS:
        pin = pair[f"{arm}_journal_sha256"]
        if pin is None:
            votes.append(None)
            continue
        PRICING.hash_pin(pin, "selected original terminal journal")
        roles[f"same_row_ballot.{arm}_journal.{pin}"] = pin
        journal = pinned_json(directory / pin, pin, "selected original terminal journal")
        cases = terminal_test_cases(directory, test, test_cache)
        vote = PACKET_BALLOT["terminal_vote"](journal, tape, row, arm, cases, roles, PRICING)
        complete = True
        if "trace_sha256" in journal:
            if trace_scope is None:
                raise ValueError("terminal trace needs its exact original release scope")
            context = {**trace_scope, "host_tape_sha256": tape, "packet_row_sha256": row, "orientation": arm,
                       "terminal_test_sha256": test}
            trace_pin = journal["trace_sha256"]
            TERMINAL_TRACE["pin_role"](trace_pin, "trace", roles, PRICING)
            trace = pinned_json(directory / trace_pin, trace_pin, "selected original terminal trace")
            complete = TERMINAL_TRACE["replay"](trace, context, journal["history_sha256"], policy, roles, PRICING,
                lambda digest: pinned_json(directory / digest, digest, "selected original terminal transition law"),
                BRANCH)
            if not complete:
                vote = None
        if full_journals is not None and complete:
            full_journals[arm][row] = journal["history_sha256"]
        votes.append(vote)
    return votes


def replay_synchronized_pair(directory, tape, row, pin, policy, actions, test_cache, roles, scope,
                             *, identical_history_rows=None):
    if actions is None:
        raise ValueError("synchronized original ballots need qualified public actions")
    TERMINAL_TRACE["pin_role"](pin, "synchronization", roles, PRICING)
    document = pinned_json(directory / pin, pin, "synchronized original terminal tables")
    test = policy["terminal_test_sha256"]
    context = {**scope, "host_tape_sha256": tape, "packet_row_sha256": row, "terminal_test_sha256": test}

    def test_at(history):
        TERMINAL_TRACE["pin_role"](history, "terminal_test_history", roles, PRICING)
        return terminal_test_cases(directory, test, test_cache).get(tape, {}).get(history)

    return TERMINAL_TRACE["synchronized"](document, context, policy, actions, test_at, roles, PRICING,
        lambda digest: pinned_json(directory / digest, digest, "selected original terminal transition law"), BRANCH,
        identical_history_rows=identical_history_rows)


def sampling_inputs(directory, selection, policy, actions):
    options = selection["packet_sampling_plan"]
    scope = {name: selection[name] for name in ("host_policy_sha256", "host_law_sha256", "all_action_support_sha256")}
    scope["terminal_test_sha256"] = policy["terminal_test_sha256"]
    expected = {**scope, "profile_sha256": selection["profile_sha256"],
                "population_audit_sha256": selection["population_audit_sha256"]}
    pin = options["classifier_sha256"]
    document = pinned_json(directory / pin, pin, "signed packet sampling classifier")
    fields = ("classifier_impl_sha256", "pass_soundness_sha256")
    PRICING.fields(document, ("format", "context", "predicate", *fields), "packet sampling classifier")
    if (document["format"] != "fv-zdr/padded-v2-residual-packet-classifier/v1"
            or document["predicate"] != "exists_lawful_policy_with_disagreeing_original_ballots"
            or PRICING.canonical(document["context"]) != PRICING.canonical(expected)):
        raise ValueError("packet sampling classifier belongs to a different predicate or original experiment scope")
    roles = {"packet_sampling_plan.classifier_sha256": pin,
             **{f"packet_sampling_plan.{key}": document[key] for key in fields}}
    if "campaign" in options:
        campaign = options["campaign"]
        pins = PACKET_CAMPAIGN["PRECOMMIT_FIELDS"]
        optional = tuple(key for key in ("rank_encoding", "synchronization_registry_sha256")
                         if isinstance(campaign, dict) and key in campaign)
        PRICING.fields(campaign, (*pins, *optional), "residual campaign precommitment")
        if campaign.get("rank_encoding", "indices") not in ("indices", "uniform_words"):
            raise ValueError("unexpected residual campaign rank encoding")
        roles.update({f"packet_sampling_plan.campaign.{key}": campaign[key] for key in pins})
        if "synchronization_registry_sha256" in campaign:
            roles["packet_sampling_plan.campaign.synchronization_registry_sha256"] = campaign["synchronization_registry_sha256"]
    if "lawful_selected_policy_evidence_sha256" in options:
        pin = options["lawful_selected_policy_evidence_sha256"]
        witness = pinned_json(directory / pin, pin, "selected lawful policy witness")
        authority = POLICY["verify_lawful_witness"](witness, policy, actions, scope, PRICING)
        roles.update({"packet_sampling_plan.lawful_selected_policy_evidence_sha256": pin,
                      "packet_sampling_plan.policy_correspondence_sha256": authority})
    return roles


def price_tape(directory, tape_pin, request_pin, shared, target, population_pin, population, branch_audit, proof_mode,
               host_policy, cut_scope, timing_actions, native_timing_cache, tester_cost=None, reviewed_tape=None,
               all_actions=None, root_assignments=None, ballot_source=None, all_policy_bound=False, sampling_planner=None,
               occurrence_replay=None):
    config = pinned_json(directory / request_pin, request_pin, "conditional price request")
    PRICING.subject_scope(config)
    subject = config["subject"]
    actual = {"workload_sha256": subject["workload_sha256"], "roster_sha256": subject["roster_sha256"],
              "roster_mass": config["roster_mass"], "workers": len(config["workers"]),
              "fuel": config["limits"]["fuel"]}
    if actual != shared or PRICING.probability(config["target"], "conditional target") != target:
        raise ValueError("conditional price changes the common workload, roster, fuel or release target")
    if PRICING.partial_packet_entries(config).keys() != set(ARMS):
        raise ValueError("each tape must account for original uncovered weight in both arms")
    roles = EVIDENCE["evidence_roles"](PRICING, config)
    attachments = EVIDENCE["matched_files"](directory, roles)
    cost_report = {}
    if tester_cost is not None:
        release, cost_pin, unit = tester_cost
        limits = config["limits"]
        if (limits["evidence_sha256"], limits["time_unit"]) != (cost_pin, unit):
            raise ValueError("pricing limits differ from the signed tester costs or their unit")
        cost_document = pinned_json(directory / cost_pin, cost_pin, "signed original tester costs")
        context = TESTER_COST["scope"](release, host_policy, tape_pin, config, PRICING)
        cost_report = {"audited_tester_cost": {"evidence_sha256": cost_pin,
                                             **TESTER_COST["replay"](cost_document, context, config, PRICING)}}
    tape_review = {}
    native_cut_rates = {}
    if reviewed_tape is not None:
        release, review = reviewed_tape
        original = review["tapes"][tape_pin]
        laws = {}
        for arm in ARMS:
            pin = original[f"original_{arm}_law_sha256"]
            law = pinned_json(directory / pin, pin, f"reviewed original {arm} arm law")
            context = REVIEW["law_scope"](tape_pin, arm, request_pin, config,
                                          all_policy_selection=release if all_policy_bound else None)
            law_inputs = REVIEW["verify_law"](law, context, PRICING, all_policy=all_policy_bound)
            laws[arm] = {"review_sha256": pin, **EVIDENCE["matched_files"](directory, law_inputs)}
            if "native_cut_kind_rates" in law:
                native_cut_rates[arm] = law["native_cut_kind_rates"]
        tape_review["reviewed_original_laws"] = laws
        if release.get("all_terminal_tests", False) and original[REVIEW["ALL_TEST_INPUT"]] is not None:
            pin = original[REVIEW["ALL_TEST_INPUT"]]
            descriptor = pinned_json(directory / pin, pin, "full-journal semantic qualification")
            evidence = REVIEW["all_test_inputs"](descriptor, release, tape_pin, original, PRICING)
            tape_review["all_terminal_tests_qualification"] = {
                "qualification_sha256": pin, "evidence": EVIDENCE["matched_files"](directory, evidence)}
            if descriptor["format"] == REVIEW["PARTIAL_VIEW_FORMAT"]:
                bound, roles = REVIEW["partial_view_bound"](descriptor, PRICING, lambda digest:
                    pinned_json(directory / digest, digest, "original stopped-view population"))
                tape_review["partial_stopped_view_bound"] = {
                    **bound, "evidence": EVIDENCE["matched_files"](directory, roles)}
        if ballot_source is None:
            expected = REVIEW["primitive_scope"](release, review, tape_pin)
            qualifier_pin = original["primitive_qualification_sha256"]
            qualifier = pinned_json(directory / qualifier_pin, qualifier_pin, "signed original primitive qualification")
            audited, evidence = PRIMITIVE_REVIEW["load"](qualifier, expected, config, PRICING,
                lambda document: read_signed(directory, document))
            tape_review["audited_primitive_claims"] = {"qualification_sha256": qualifier_pin, **audited,
                                                       "evidence": EVIDENCE["matched_files"](directory, evidence)}
    audited_attachments, audited_branches = {}, {}
    for orientation in ARMS:
        root_ids = None
        if population is not None:
            claim = config["partial_packet"][orientation]
            pin = claim["evidence_sha256"]
            document = pinned_json(directory / pin, pin, f"{orientation} attachment")
            counts, roles, root_ids = AUDIT["replay"](document, orientation=orientation, tape_pin=tape_pin,
                population_pin=population_pin, population=population, arm=config["outer"][orientation],
                claim=claim, pricing=PRICING, cut_scope=cut_scope,
                read_certificate=lambda pin: pinned_json(directory / pin, pin, "context-bound typed cut"),
                replay_native=lambda scope, cut, source: replay_native_cut(directory, scope, cut, source))
            audited_attachments[orientation] = {"attachment_sha256": pin, **counts,
                                                "evidence": EVIDENCE["matched_files"](directory, roles)}
            if orientation in native_cut_rates:
                reviewed_law = tape_review["reviewed_original_laws"][orientation]
                reviewed_law["native_cut_kind_rates"] = REVIEW["check_native_cut_rates"](
                    native_cut_rates[orientation], counts, PRICING)
        if branch_audit:
            arm = config["outer"][orientation]
            pin = arm["evidence_sha256"]
            document = pinned_json(directory / pin, pin, f"{orientation} compact branch")
            authorize_root = None
            if root_assignments is not None:
                attachment = config["partial_packet"][orientation]["evidence_sha256"]
                authorized = ROOT_AUDIT["authorization"](root_assignments.pop(pin, None), attachment, len(root_ids))

                def authorize_root(index, root, node, roles):
                    return ROOT_AUDIT["original"](authorized[index], root, node, roles, PRICING)

            def qualified_timing(index, action, tables, roles):
                key = TIMING["action_key"](PRICING, pin, index, action, occurrences=occurrence_replay is not None)

                def native(sample, reply, roles):
                    verify_original_native_timing(directory, sample, reply, action, host_policy, native_timing_cache, roles)

                qualifier = TIMING["uncertified"] if occurrence_replay is None else TIMING["certified_indices"]
                return qualifier(PRICING, timing_actions.pop(key, None), tables, roles, native)

            branch_scope = dict(orientation=orientation, tape_pin=tape_pin, arm=arm, attached_roots=root_ids,
                                pricing=PRICING, optional_ticket=proof_mode == "optional_ticket",
                                host_policy=host_policy, timing=None if timing_actions is None else qualified_timing,
                                all_actions=all_actions, authorize_root=authorize_root)
            if occurrence_replay is None:
                counts, roles = BRANCH["replay"](document, **branch_scope)
            else:
                counts, roles = occurrence_replay(document, legacy=BRANCH, **branch_scope)
            audited_branches[orientation] = {"branch_sha256": pin, **counts,
                                             "evidence": EVIDENCE["matched_files"](directory, roles)}
    mass = None
    if ballot_source is not None:
        ballot_rows, terminal_tests, context = ballot_source
        scope = {**context, "price_request_sha256": request_pin}

        journals = {arm: {} for arm in ARMS}

        def replay_pair(row, pair, roles):
            return replay_terminal_pair(directory, tape_pin, row, pair, host_policy, terminal_tests, roles, scope,
                                        full_journals=journals)

        identical_history_rows = set()

        def replay_sync(row, pin, roles):
            return replay_synchronized_pair(directory, tape_pin, row, pin, host_policy, all_actions, terminal_tests,
                                            roles, scope, identical_history_rows=identical_history_rows)

        sampling = reviewed_tape[0].get("packet_sampling_plan") if reviewed_tape else None
        ballot, roles = PACKET_BALLOT["charge"](ballot_rows, population, PRICING, replay_pair, replay_sync,
            plan_sampling=sampling is not None,
            lawful_selected_policy=sampling is not None and "lawful_selected_policy_evidence_sha256" in sampling)
        if any(journals.values()):
            histogram = PACKET_BALLOT["journal_distance"](population, journals)
            ballot["full_journal_distribution"] = histogram
            ballot["selected_policy_any_test_packet_upper"] = str(Fraction(
                histogram["original_weight"] - histogram["overlap_weight_lower"], histogram["original_weight"]))
        if sampling is not None:
            occurrences = ballot.pop("sampling_occurrences")
            passed = sum(row["weight"] for row in occurrences if row["classification"] == "synchronized")
            failed = sum(row["weight"] for row in occurrences if row["classification"] == "witnessed_disagreement")
            budget = (sampling["charge_budget_by_tape"][tape_pin] if "charge_budget_by_tape" in sampling
                      else sampling["charge_budget"])
            tape_review["packet_sampling_plan"] = {
                **sampling_planner(config["roster_mass"], passed, failed, budget,
                                   sampling["false_approval_risk"]),
                "occurrences": occurrences,
            }
        if "policy_uniform_disagreement_weight_upper" in ballot:
            history_weight = sum(weight for row, weight in population if row in identical_history_rows)
            ballot["identical_full_history_weight"] = history_weight
            ballot["fixed_tables_any_test_packet_upper"] = str(1 - Fraction(history_weight, config["roster_mass"]))
            uniform_weight = ballot["policy_uniform_disagreement_weight_upper"]
            ballot["policy_uniform_packet_upper"] = str(Fraction(uniform_weight, config["roster_mass"]))
        tape_review["audited_same_row_ballots"] = {**ballot, "evidence": EVIDENCE["matched_files"](directory, roles)}
        mass = ballot["disagreement_weight_upper"]
    result = {"request_sha256": request_pin, "evidence": attachments,
              "price": PRICING.evaluate(config, same_row_mass=mass),
              **cost_report, **tape_review}
    if audited_attachments:
        result["audited_original_attachments"] = audited_attachments
    if audited_branches:
        result["audited_branch_reserves"] = audited_branches
    return result


def aggregate(tapes, prices):
    totals = {side: lcm(*(row["price"]["outer"][side]["total"] for row in prices.values())) for side in ARMS}
    allowances = {pin: Fraction(row["price"]["raw_gap_upper"]) for pin, row in prices.items()}
    precision = lcm(*(part.denominator for part in allowances.values()))
    mass = sum(weight for _, weight in tapes)
    allowance = sum(weight * allowances[pin] for pin, weight in tapes if weight)
    raw = allowance / mass
    certificates = {}
    for pin, row in prices.items():
        sides = row["price"]["outer"]
        certificates[pin] = {**row, "allowance_units": int(precision * allowances[pin]),
                             "arm_scale": {side: totals[side] // sides[side]["total"] for side in ARMS}}
    return {
        "original_tape_mass": mass,
        "common_conditional_denominator": totals,
        "aggregate_ballot_denominator": {side: total * mass for side, total in totals.items()},
        "allowance_precision": precision,
        "raw_weighted_gap_upper": str(raw),
        "weighted_gap_upper": str(min(raw, 1)),
        "uniform_gap_upper": str(min(max(allowances.values()), 1)),
        "fixed_tape_certificates": certificates,
    }


def aggregate_policy_uniform_packet(tapes, prices, *, field="policy_uniform_packet_upper", key="policy_uniform_packet"):
    bounds = {pin: row["audited_same_row_ballots"][field]
              for pin, row in prices.items()
              if field in row.get("audited_same_row_ballots", {})}
    if not bounds:
        return {}
    support = {pin: Fraction(bounds.get(pin, 1)) for pin in prices}
    mass = sum(weight for _, weight in tapes)
    return {key: {
        "per_tape_upper": {pin: str(value) for pin, value in support.items()},
        "original_weighted_upper": str(sum(weight * support[pin] for pin, weight in tapes if weight) / mass),
        "any_weighting_upper": str(max(support.values())),
    }}


def selected_journal_application(tapes, prices, target, *, all_tests=False):
    per_tape = {}
    for tape, row in prices.items():
        if all_tests and "all_terminal_tests_qualification" not in row:
            per_tape[tape] = {"gap_upper": "1", "basis": "unqualified_tape"}
            continue
        price = row["price"]
        old_packet = Fraction(price["packet_upper"])
        audit = row.get("audited_same_row_ballots", {})
        packet = Fraction(audit.get("selected_policy_any_test_packet_upper", "1"))
        if not all_tests:
            packet = min(old_packet, packet)
        other = Fraction(price["raw_gap_upper"]) - old_packet
        upper = min(Fraction(1), other + packet)
        per_tape[tape] = {"packet_upper": str(packet), "exterior_and_uncovered_upper": str(other),
                          "gap_upper": str(upper)}
        if "partial_stopped_view_bound" in row:
            direct = Fraction(row["partial_stopped_view_bound"]["gap_upper"])
            per_tape[tape].update(partial_stopped_view_upper=str(direct), gap_upper=str(min(upper, direct)))
    mass = sum(weight for _, weight in tapes)
    weighted = sum(weight * Fraction(per_tape[tape]["gap_upper"]) for tape, weight in tapes if weight) / mass
    scope = "selected_policy_and_all_full_journal_tests" if all_tests else "selected_policy_and_selected_terminal_test"
    return {"scope": scope,
            "status": "requires_independent_semantic_qualification",
            "per_tape": per_tape, "original_weighted_gap_upper": str(weighted),
            "fits_original_weighted_target_conditionally": weighted <= target}


def audited_exterior_by_arm(record):
    details = {}
    for arm in ARMS:
        price = record["price"]["outer"][arm]
        audit = record["audited_branch_reserves"][arm]
        if (audit.get("exterior_action_scope") != "all_allowed_public_actions"
                or audit.get("source_brackets_audited") is not True or "authorized_exterior_roots" not in audit):
            raise ValueError("audited exterior requires original all-action, timing and root qualification")
        total = PRICING.natural(price["total"], "original exterior volume", 1)
        claimed = PRICING.natural(price["retained"], "priced retained weight")
        audited = PRICING.natural(audit["computed_retained_weight"], "authorized audited retained weight")
        if not claimed <= audited <= total:
            raise ValueError("audited retention is inconsistent with original volume or priced reserves")
        details[arm] = {"total": total, "claimed_retained": claimed, "audited_retained": audited,
                        "loss_reduction": str(Fraction(audited - claimed, total))}
    return details


def aggregate_all_policy_bound(tapes, prices, target, *, envelope_caps=None, audited_exterior=False,
                               cap_basis="conditional_row_disagreement_envelope"):
    qualifications = {
        "conditional_row_disagreement_envelope": "conditional_on_all_planned_envelope_budgets_and_original_qualifications",
        "classified_distinct_original_units": "requires_original_classification_soundness_and_independent_semantic_qualification",
        "sampled_original_synchronizations": "requires_independent_semantic_qualification",
    }
    per_tape = {}
    clipped = {}
    raw = {}
    for tape, record in prices.items():
        price = record["price"]
        ballot = record["audited_same_row_ballots"]
        packet = PRICING.probability(ballot.get("policy_uniform_packet_upper", "1"), "all-policy packet upper")
        basis = "synchronized_original_ballots" if "policy_uniform_packet_upper" in ballot else "trivial_upper_one"
        if envelope_caps is not None and envelope_caps[tape] < packet:
            packet = envelope_caps[tape]
            basis = cap_basis
        exterior = sum(Fraction(price["outer"][arm]["loss"]) for arm in ARMS)
        details = {}
        if audited_exterior:
            by_arm = audited_exterior_by_arm(record)
            exterior = sum(Fraction(item["total"] - item["audited_retained"], item["total"])
                           for item in by_arm.values())
            details["exterior_by_arm"] = by_arm
        uncovered = sum(Fraction(price["partial_packet"][arm]["charge"]) for arm in ARMS)
        raw[tape] = packet + exterior + uncovered
        clipped[tape] = min(raw[tape], Fraction(1))
        per_tape[tape] = {
            **details,
            "packet_upper": str(packet),
            "packet_basis": basis,
            "exterior_loss": str(exterior),
            "uncovered_loss": str(uncovered),
            "raw_gap_upper": str(raw[tape]),
            "clipped_gap_upper": str(clipped[tape]),
        }
    mass = sum(weight for _, weight in tapes)
    weighted = sum(weight * clipped[tape] for tape, weight in tapes if weight) / mass
    raw_weighted = sum(weight * raw[tape] for tape, weight in tapes if weight) / mass
    maximum = max(clipped.values())
    return {
        "status": qualifications[cap_basis] if envelope_caps is not None else "requires_independent_semantic_qualification",
        "scope": "all_lawful_policies_on_original_positive_tape_support",
        "per_tape": per_tape,
        "raw_original_weighted_gap_upper": str(raw_weighted),
        "original_weighted_gap_upper": str(weighted),
        "maximum_per_tape_gap_upper": str(maximum),
        "fits_original_weighted_target_conditionally": weighted <= target,
        "fits_maximum_target_conditionally": maximum <= target,
    }


def graph_application_bound(graph, reference, transfer, tapes, fuel, target):
    per_tape = {}
    clipped = {}
    for tape, arms in graph["by_tape"].items():
        model = Fraction(reference["per_tape"][tape]["clipped_gap_upper"])
        losses = {arm: PRICING.probability(arms[arm]["mismatch_upper"], "graph mismatch") for arm in ARMS}
        raw = model + sum(losses.values())
        clipped[tape] = min(Fraction(1), raw)
        per_tape[tape] = {"modeled_clipped_gap_upper": str(model), "raw_gap_upper": str(raw),
                          "clipped_gap_upper": str(clipped[tape]),
                          "mismatch_upper_by_arm": {arm: str(loss) for arm, loss in losses.items()}}
    mass = sum(weight for _, weight in tapes)
    weighted = sum(weight * clipped[tape] for tape, weight in tapes if weight) / mass
    maximum = max(clipped.values())
    return {"status": "conditional_on_qualified_execution_kernel_graph", "scope": reference["scope"],
            "fuel": fuel, "target": str(target), "reference_bound_status": reference["status"],
            "qualification_sha256": transfer["qualification_sha256"], "kernel_graph_sha256": graph["kernel_graph_sha256"],
            "per_tape": per_tape, "original_tape_mass": mass, "original_weighted_gap_upper": str(weighted),
            "maximum_per_tape_gap_upper": str(maximum), "fits_original_weighted_target_conditionally": weighted <= target,
            "fits_maximum_target_conditionally": maximum <= target}


def replay(manifest, expected_manifest_sha256, evidence_directory, packet_campaign_sha256=None,
           installed_response_sha256=None):
    selection = pinned_json(manifest, expected_manifest_sha256, "independently reviewed manifest")
    fields = ("format", "profile_sha256", "proof_sha256", "qualification_sha256",
              "host_law_sha256", "shared", "price_requests", "target")
    if isinstance(selection, dict):
        fields += tuple(name for name in ("proof_mode", "serial_witness_sha256", "population_audit_sha256",
                                          "compact_branch_audit", "host_policy_sha256", "cut_binding_audit",
                                          "timing_assignment_sha256", "tester_cost_qualification_sha256",
                                          "qualification_mode", "all_action_support_sha256", "root_assignment_sha256",
                                          "same_row_ballots_sha256", "all_policy_bound", "all_terminal_tests", "packet_sampling_plan",
                                          "host_law_intervals", "execution_law_transfer")
                        if name in selection)
    PRICING.fields(selection, fields, "release selection")
    if selection["format"] != FORMAT:
        raise ValueError("unexpected serial release selection format")
    proof_mode = selection.get("proof_mode", "direct_return")
    if not isinstance(proof_mode, str) or proof_mode not in THEOREMS:
        raise ValueError("unexpected serial application proof mode")
    branch_audit = selection.get("compact_branch_audit", False)
    if type(branch_audit) is not bool:
        raise ValueError("compact branch audit must be a Boolean")
    branch_audit = branch_audit or "host_policy_sha256" in selection
    if proof_mode == "optional_ticket" and not branch_audit:
        raise ValueError("optional-ticket pricing needs the audited conservative credit for its original coupling")
    signed_review = selection.get("qualification_mode") == "signed_review"
    direct_ballots = "same_row_ballots_sha256" in selection
    if installed_response_sha256 is not None:
        PRICING.hash_pin(installed_response_sha256, "installed response selection")
        if not (signed_review and direct_ballots):
            raise ValueError("installed response requires a signed release review and singleton packet ballots")
    all_policy_bound = selection.get("all_policy_bound", False)
    if type(all_policy_bound) is not bool:
        raise ValueError("all-policy bound selection must be a Boolean")
    if all_policy_bound and (not signed_review or not direct_ballots or not set(REVIEW["ALL_POLICY_SCOPE"]) <= selection.keys()):
        raise ValueError("all-policy bound needs signed release review, original same-row ballots, and signed action, root and timing audits")
    law_intervals = selection.get("host_law_intervals")
    if "host_law_intervals" in selection:
        if not all_policy_bound:
            raise ValueError("host law intervals require the signed all-policy application bound")
        PRICING.fields(law_intervals, ("by_tape", "other", "qualification_sha256"), "host law intervals")
    transfer = selection.get("execution_law_transfer")
    if "execution_law_transfer" in selection:
        if not all_policy_bound:
            raise ValueError("execution law transfer requires the signed all-policy application bound")
        fields = ("qualification_sha256",)
        if isinstance(transfer, dict):
            fields += tuple(key for key in ("by_tape", "kernel_tables_sha256", "kernel_graph_sha256",
                                            "kernel_graph_histories_sha256", "kernel_graph_native_returns_sha256",
                                            "kernel_graph_rosters_sha256") if key in transfer)
        PRICING.fields(transfer, fields, "execution law transfer")
        if "by_tape" not in transfer and ("kernel_graph_sha256" not in transfer or "kernel_tables_sha256" in transfer):
            raise ValueError("execution transfer needs a graph or a schedule for its kernel tables")
        if "kernel_graph_histories_sha256" in transfer and "kernel_graph_sha256" not in transfer:
            raise ValueError("execution kernel histories need the selected graph")
        if "kernel_graph_rosters_sha256" in transfer and "kernel_graph_sha256" not in transfer:
            raise ValueError("execution kernel rosters require the selected partial graph")
        if "kernel_graph_native_returns_sha256" in transfer and "kernel_graph_histories_sha256" not in transfer:
            raise ValueError("native graph returns require the selected graph history witness")
    per_tape_budgets = None
    if "packet_sampling_plan" in selection:
        if not all_policy_bound:
            raise ValueError("packet sampling plan requires the signed all-policy bound")
        sampling = selection["packet_sampling_plan"]
        per_tape_budget = isinstance(sampling, dict) and "charge_budget_by_tape" in sampling
        budget_field = "charge_budget_by_tape" if per_tape_budget else "charge_budget"
        fields = (budget_field, "false_approval_risk", "classifier_sha256")
        if isinstance(sampling, dict) and "lawful_selected_policy_evidence_sha256" in sampling:
            fields += ("lawful_selected_policy_evidence_sha256",)
        if isinstance(sampling, dict) and "campaign" in sampling:
            fields += ("campaign",)
        PRICING.fields(sampling, fields, "packet sampling plan")
        if per_tape_budget:
            per_tape_budgets = sampling[budget_field]
            if type(per_tape_budgets) is not dict:
                raise ValueError("per-tape packet charge budgets require a map")
            for budget in per_tape_budgets.values():
                PRICING.probability(budget, "per-tape packet charge budget")
        else:
            PRICING.probability(sampling[budget_field], "packet charge budget")
        PRICING.probability(sampling["false_approval_risk"], "false approval risk")
    if packet_campaign_sha256 is not None:
        PRICING.hash_pin(packet_campaign_sha256, "post-plan campaign descriptor")
        if "campaign" not in selection.get("packet_sampling_plan", {}):
            raise ValueError("post-plan replay requires a campaign precommitted by the signed manifest")
    if "qualification_mode" in selection and not signed_review:
        raise ValueError("unexpected serial release qualification mode")
    if "timing_assignment_sha256" in selection and (proof_mode != "optional_ticket" or "host_policy_sha256" not in selection):
        raise ValueError("signed timing requires original optional tickets and the selected public host policy")
    if "all_action_support_sha256" in selection and (proof_mode != "optional_ticket" or "host_policy_sha256" not in selection):
        raise ValueError("complete action audit needs optional tickets and the original public projection")
    if "root_assignment_sha256" in selection and (proof_mode != "optional_ticket"
            or not {"host_policy_sha256", "population_audit_sha256"} <= selection.keys()):
        raise ValueError("exterior root qualification needs optional tickets, the original population and public projection")
    cut_binding = selection.get("cut_binding_audit", False)
    if type(cut_binding) is not bool:
        raise ValueError("cut binding audit must be a Boolean")
    if cut_binding and "population_audit_sha256" not in selection:
        raise ValueError("cut binding audit needs the original packet population")
    all_tests = selection.get("all_terminal_tests", False)
    if type(all_tests) is not bool:
        raise ValueError("all_terminal_tests must be a Boolean")
    if all_tests and not (signed_review and direct_ballots):
        raise ValueError("all_terminal_tests requires signed release review and an original singleton ballot selection")
    if signed_review:
        required = {"serial_witness_sha256", "population_audit_sha256", "host_policy_sha256",
                    "timing_assignment_sha256"}
        if not direct_ballots:
            required.add("tester_cost_qualification_sha256")
        if proof_mode != "optional_ticket" or not cut_binding or not required <= selection.keys():
            raise ValueError("signed release review needs the optional-ticket proof, custody, original cuts and signed timing, with costs for primitive pricing")
    target = PRICING.probability(selection["target"], "release target")
    shared = selection["shared"]
    PRICING.fields(shared, ("workload_sha256", "roster_sha256", "roster_mass", "workers", "fuel"),
                   "common serial experiment")
    for field in ("workload_sha256", "roster_sha256"):
        PRICING.hash_pin(shared[field], field)
    for field, minimum in (("roster_mass", 1), ("workers", 1), ("fuel", 0)):
        PRICING.natural(shared[field], field, minimum)
    if direct_ballots and (proof_mode != "optional_ticket" or shared["workers"] != 1
            or not {"population_audit_sha256", "host_policy_sha256"} <= selection.keys()):
        raise ValueError("same-row ballots require optional tickets, the original singleton population and host policy")
    if "tester_cost_qualification_sha256" in selection and (proof_mode not in TESTER_COST["TERMINAL_PROOFS"]
            or "host_policy_sha256" not in selection or shared["workers"] != 1):
        raise ValueError("signed tester costs require the terminal singleton profile and original host policy")
    profile = qualified_sources(selection["profile_sha256"], selection["proof_sha256"], proof_mode)

    law_pin = selection["host_law_sha256"]
    PRICING.hash_pin(law_pin, "original host law")
    tapes = tape_law(pinned_json(evidence_directory / law_pin, law_pin, "original host law"))
    requests = requests_for_support(selection["price_requests"], tapes)
    if per_tape_budgets is not None and per_tape_budgets.keys() != requests.keys():
        raise ValueError("packet charge budgets must cover the exact positive-weight original tape support")
    roles = {"release_qualification": selection["qualification_sha256"],
             **{f"original_tape.{pin}": pin for pin, _ in tapes}}
    if transfer is not None:
        roles["execution_law_transfer.qualification_sha256"] = transfer["qualification_sha256"]
    if law_intervals is not None:
        roles["host_law_intervals.qualification_sha256"] = law_intervals["qualification_sha256"]
    review = None
    if signed_review:
        pin = selection["qualification_sha256"]
        descriptor = pinned_json(evidence_directory / pin, pin, "signed release review")
        review, review_roles = REVIEW["load"](descriptor, selection, requests, PRICING,
                                             lambda document: read_signed(evidence_directory, document))
        roles.update(review_roles)
    kernel_audit = None
    if transfer is not None and "kernel_tables_sha256" in transfer:
        pin = transfer["kernel_tables_sha256"]
        PRICING.hash_pin(pin, "execution kernel tables")
        document = pinned_json(evidence_directory / pin, pin, "execution kernel tables")
        audit_kernels = runpy.run_path(str(HERE / "execution_kernel_audit.py"))["check"]
        checked, kernel_roles = audit_kernels(document, selection, transfer["by_tape"], requests, shared["fuel"], PRICING)
        roles.update(kernel_roles)
        roles["execution_law_transfer.kernel_tables_sha256"] = pin
        kernel_audit = {"by_tape": checked, "kernel_tables_sha256": pin}
    host_policy = None
    if "host_policy_sha256" in selection:
        pin = selection["host_policy_sha256"]
        PRICING.hash_pin(pin, "original host policy replay")
        host_policy = pinned_json(evidence_directory / pin, pin, "original host policy replay")
        roles.update(POLICY["validate"](host_policy, law_pin, requests, PRICING))
        roles["original_host_policy_replay"] = pin
    population = None
    population_pin = selection.get("population_audit_sha256")
    if "population_audit_sha256" in selection:
        PRICING.hash_pin(population_pin, "original packet population")
        document = pinned_json(evidence_directory / population_pin, population_pin, "original packet population")
        population = AUDIT["original_population"](document, shared, PRICING)
        roles["original_packet_population"] = population_pin
        roles.update({f"original_packet_row.{pin}": pin for pin, _ in population})
    timing_actions = None
    occurrence_replay = None
    all_actions = None
    action_scope = {name: selection[name] for name in ("profile_sha256", "proof_sha256", "host_law_sha256", "shared")}
    if host_policy is not None:
        action_scope["host_policy_sha256"] = selection["host_policy_sha256"]
    action_scope["population_audit_sha256"] = population_pin
    if "all_action_support_sha256" in selection:
        proof = pinned_json(ALL_POLICY_ACTION, ALL_POLICY_ACTION_SHA256, "all-policy action certification proof")
        checked_proof(proof, "verified")
        if direct_ballots:
            proof = pinned_json(ALL_POLICY_SAME_ROW, ALL_POLICY_SAME_ROW_SHA256, "all-policy same-row application proof")
            checked_proof(proof, "verified_joined_graph")
        else:
            proof = pinned_json(ALL_POLICY_APPLICATION, ALL_POLICY_APPLICATION_SHA256, "all-policy application proof")
            checked_proof(proof, "verified_joined_graph")
        pin = selection["all_action_support_sha256"]
        support = pinned_json(evidence_directory / pin, pin, "complete public action support")
        all_actions, action_roles = ACTION_SUPPORT["load"](support, action_scope, PRICING,
                                                           lambda document: read_signed(evidence_directory, document))
        roles.update(action_roles)
        roles["all_action_support"] = pin
        action_scope["all_action_support_sha256"] = pin
    graph_audit = None
    native_timing_cache = {}
    terminal_tests = {}
    if transfer is not None and "kernel_graph_sha256" in transfer:
        pin = transfer["kernel_graph_sha256"]
        PRICING.hash_pin(pin, "execution kernel graph")
        graph = pinned_json(evidence_directory / pin, pin, "execution kernel graph")
        partial_graph = isinstance(graph, dict) and graph.get("format") == "fv-zdr/padded-v2-execution-kernel-lower-graph/v1"
        original_graph = graph
        if "kernel_graph_rosters_sha256" in transfer and not partial_graph:
            raise ValueError("execution kernel rosters require a partial graph")
        if partial_graph:
            check_graph = runpy.run_path(str(HERE / "partial_kernel_graph.py"))["check"]
            graph_bounds, graph_roles, graph = check_graph(graph, selection, requests, shared["fuel"], PRICING,
                                                           all_actions, return_graph=True)
        else:
            check_graph = runpy.run_path(str(HERE / "kernel_graph.py"))["check"]
            graph_bounds, graph_roles = check_graph(graph, selection, requests, shared["fuel"], PRICING, all_actions)
        roles.update(graph_roles)
        roles["execution_law_transfer.kernel_graph_sha256"] = pin
        graph_audit = {"by_tape": graph_bounds, "kernel_graph_sha256": pin}
        if "kernel_graph_rosters_sha256" in transfer:
            roster_pin = transfer["kernel_graph_rosters_sha256"]
            PRICING.hash_pin(roster_pin, "execution kernel rosters")

            def read_roster(digest):
                return pinned_json(evidence_directory / digest, digest, "protected execution kernel roster")

            check_rosters = runpy.run_path(str(HERE / "kernel_graph_rosters.py"))["check"]
            roster_audit, roster_roles = check_rosters(read_roster(roster_pin), original_graph, pin,
                                                       PRICING, read_roster)
            roles.update(roster_roles)
            roles["execution_law_transfer.kernel_graph_rosters_sha256"] = roster_pin
            graph_audit["kernel_graph_rosters_sha256"] = roster_pin
            graph_audit["original_kernel_rosters"] = roster_audit
        if "kernel_graph_histories_sha256" in transfer:
            history_pin = transfer["kernel_graph_histories_sha256"]
            PRICING.hash_pin(history_pin, "execution graph histories")
            histories = pinned_json(evidence_directory / history_pin, history_pin, "execution graph histories")
            votes = terminal_test_cases(evidence_directory, host_policy["terminal_test_sha256"], terminal_tests)
            check_histories = runpy.run_path(str(HERE / "kernel_graph_histories.py"))["check"]
            roles.update(check_histories(histories, graph, pin, host_policy, votes, PRICING, BRANCH))
            roles["execution_law_transfer.kernel_graph_histories_sha256"] = history_pin
            graph_audit["kernel_graph_histories_sha256"] = history_pin
            if "kernel_graph_native_returns_sha256" in transfer:
                native_pin = transfer["kernel_graph_native_returns_sha256"]
                PRICING.hash_pin(native_pin, "native graph returns")
                native_doc = pinned_json(evidence_directory / native_pin, native_pin, "selected native graph returns")
                check_native_edges = runpy.run_path(str(HERE / "kernel_graph_native_returns.py"))["check"]

                def verify_edge(sample, reply, action, evidence):
                    verify_original_native_timing(evidence_directory, sample, reply, action, host_policy,
                                                  native_timing_cache, evidence)

                def verify_scope(endorsement, descriptor_pin, expected):
                    check_native_graph_scope(evidence_directory, endorsement, descriptor_pin, expected)

                edges, native_roles = check_native_edges(native_doc, graph, pin, histories, history_pin,
                                                         PRICING, TIMING, verify_edge, verify_scope)
                roles.update(native_roles)
                roles["execution_law_transfer.kernel_graph_native_returns_sha256"] = native_pin
                graph_audit["native_return_edges"] = edges
                graph_audit["kernel_graph_native_returns_sha256"] = native_pin
    sampling_planner = None
    if "packet_sampling_plan" in selection:
        roles.update(sampling_inputs(evidence_directory, selection, host_policy, all_actions))
        check_proof_group([(pinned_json(PROOF / name / "evidence.json", digest, name), field)
                           for name, field, digest in PACKET_SAMPLING_PROOFS])
        sampling_planner = runpy.run_path(str(PROOF / "padded-v2-residual-sampling/plan.py"))["plan"]
    root_assignments = None
    if "root_assignment_sha256" in selection:
        pin = selection["root_assignment_sha256"]
        descriptor = pinned_json(evidence_directory / pin, pin, "exterior root qualification selection")
        root_assignments, root_roles = ROOT_AUDIT["load"](descriptor, action_scope, PRICING,
                                                        lambda document: read_signed(evidence_directory, document))
        roles.update(root_roles)
        roles["root_assignment"] = pin
    ballot_tapes = None
    if direct_ballots:
        proof = pinned_json(SAME_ROW_BALLOT, SAME_ROW_BALLOT_SHA256, "same-row ballot application proof")
        checked_proof(proof, "verified_joined_graph")
        pin = selection["same_row_ballots_sha256"]
        descriptor = pinned_json(evidence_directory / pin, pin, "same-row ballot selection")
        ballot_tapes, ballot_roles = PACKET_BALLOT["load"](descriptor, action_scope, requests, PRICING,
                                                          lambda document: read_signed(evidence_directory, document))
        roles.update(ballot_roles)
        roles["same_row_ballots"] = pin
    if "timing_assignment_sha256" in selection:
        pin = selection["timing_assignment_sha256"]
        timing = pinned_json(evidence_directory / pin, pin, "timing qualification selection")
        timing_actions, timing_roles = TIMING["load"](timing, action_scope, PRICING,
            lambda document: read_signed(evidence_directory, document))
        roles.update(timing_roles)
        roles["original_timing_selection"] = pin
        if timing["format"] == TIMING["OCCURRENCE_FORMAT"]:
            proof = pinned_json(OCCURRENCE_TIMING_PROOF, OCCURRENCE_TIMING_SHA256, "occurrence timing credit proof")
            checked_proof(proof, "verified")
            occurrence_replay = runpy.run_path(str(HERE / "branch_timing_occurrences.py"))["replay"]
    tester_costs = {}
    unit = None
    if "tester_cost_qualification_sha256" in selection:
        TESTER_COST["checked_meter"](PRICING)
        tester_costs, unit, cost_roles = cost_selection(
            evidence_directory, selection["tester_cost_qualification_sha256"], requests)
        roles.update(cost_roles)
    for role, pin in roles.items():
        PRICING.hash_pin(pin, role)
    inputs = EVIDENCE["matched_files"](evidence_directory, roles)
    witness_report = {}
    if "serial_witness_sha256" in selection:
        pin = selection["serial_witness_sha256"]
        PRICING.hash_pin(pin, "serial witness request")
        request = pinned_json(evidence_directory / pin, pin, "serial witness request")
        witness = subprocess.run(
            [sys.executable, "-B", HERE / "signed_witness.py", evidence_directory],
            input=PRICING.canonical(request), capture_output=True,
        )
        if witness.returncode:
            raise ValueError(witness.stderr.decode(errors="replace").strip())
        witness_report = {"verified_serial_witness": {"request_sha256": pin, **json.loads(witness.stdout)}}
    review_report = {}
    if review is not None:
        lifecycle = REVIEW["verify_lifecycle"](review, witness_report["verified_serial_witness"], PRICING)
        review_report = {"verified_release_review": {
            "statement_sha256": descriptor["statement_sha256"],
            "observer_key_sha256": descriptor["observer_key_sha256"],
            "lifecycle": lifecycle,
            "arithmetic_scope": "selected_host_policy_and_original_tape_support",
            "allowed_host_strategy_coverage_sha256": review["premises"]["allowed_host_strategy_coverage_sha256"],
        }}
    cut_scope = None
    if cut_binding:
        cut_scope = {"profile_sha256": selection["profile_sha256"], "proof_sha256": selection["proof_sha256"],
                     "fuel": shared["fuel"]}
    prices = {}
    for pin, path in requests.items():
        prices[pin] = price_tape(evidence_directory, pin, path, shared, target, population_pin, population,
                                 branch_audit, proof_mode, host_policy, cut_scope, timing_actions, native_timing_cache,
                                 tester_cost=(selection, tester_costs[pin], unit) if tester_costs else None,
                                 reviewed_tape=(selection, review) if review is not None else None,
                                 all_actions=all_actions, root_assignments=root_assignments,
                                 ballot_source=None if ballot_tapes is None else (ballot_tapes[pin], terminal_tests, action_scope),
                                 all_policy_bound=all_policy_bound, sampling_planner=sampling_planner,
                                 occurrence_replay=occurrence_replay)
    if timing_actions:
        raise ValueError("signed timing names an unselected original branch action")
    if root_assignments:
        raise ValueError("signed exterior roots name an unselected original branch")
    result = aggregate(tapes, prices)
    if occurrence_replay is not None:
        result["occurrence_timing_credit_proof_sha256"] = OCCURRENCE_TIMING_SHA256
    if cut_binding:
        proof = pinned_json(NATIVE_CUT_WEIGHT, NATIVE_CUT_WEIGHT_SHA256, "original native cut weight proof")
        checked_proof(proof, "verified")
        result["native_cut_weight_proof_sha256"] = NATIVE_CUT_WEIGHT_SHA256
        result["native_cut_kind_rate_intervals"] = AUDIT["mixture_intervals"](tapes, prices, ARMS)
    result.update(aggregate_policy_uniform_packet(tapes, prices))
    result.update(aggregate_policy_uniform_packet(tapes, prices, field="selected_policy_any_test_packet_upper",
                                                 key="selected_policy_any_test_packet"))
    result.update(aggregate_policy_uniform_packet(tapes, prices, field="fixed_tables_any_test_packet_upper",
                                                key="fixed_tables_any_test_packet"))
    if all_tests:
        application = pinned_json(ALL_JOURNAL_TESTS, ALL_JOURNAL_TESTS_SHA256, "all terminal tests application proof")
        clipping = pinned_json(CLIPPED_TAPE_ALLOWANCES, CLIPPED_TAPE_ALLOWANCES_SHA256, "clipped tape allowances")
        check_proof_group([(application, "verified_joined_graph"), (clipping, "verified")])
        result["all_terminal_tests_application_proof_sha256"] = ALL_JOURNAL_TESTS_SHA256
        result["clipped_tape_allowances_proof_sha256"] = CLIPPED_TAPE_ALLOWANCES_SHA256
        if any("partial_stopped_view_bound" in row for row in prices.values()):
            theorem = pinned_json(PARTIAL_VIEW_LAWS, PARTIAL_VIEW_LAWS_SHA256, "partial stopped-view theorem")
            checked_proof(theorem, "verified")
            result["partial_stopped_view_proof_sha256"] = PARTIAL_VIEW_LAWS_SHA256
        result["selected_policy_all_terminal_tests_application"] = selected_journal_application(
            tapes, prices, target, all_tests=True)
    if all_policy_bound:
        proof = pinned_json(CLIPPED_TAPE_ALLOWANCES, CLIPPED_TAPE_ALLOWANCES_SHA256,
                            "per-tape clipped allowance proof")
        reserve_proof = pinned_json(BRANCH_RESERVE_READOUT, BRANCH_RESERVE_READOUT_SHA256, "audited reserve readout")
        application_proof = pinned_json(AUDITED_EXTERIOR_PROOF, AUDITED_EXTERIOR_SHA256, "audited exterior application")
        check_proof_group([(proof, "verified"), (reserve_proof, "verified"),
                           (application_proof, "verified_joined_graph")])
        result["all_policy_application_bound"] = aggregate_all_policy_bound(tapes, prices, target)
        result["audited_exterior_application_proof_sha256"] = AUDITED_EXTERIOR_SHA256
        result["branch_reserve_readout_proof_sha256"] = BRANCH_RESERVE_READOUT_SHA256
        result["application_bound_with_audited_exterior"] = aggregate_all_policy_bound(
            tapes, prices, target, audited_exterior=True)
        result["clipped_tape_allowances_proof_sha256"] = CLIPPED_TAPE_ALLOWANCES_SHA256
    if law_intervals is not None:
        proof = pinned_json(HOST_LAW_INTERVALS_PROOF, HOST_LAW_INTERVALS_SHA256, "uncertain common host law")
        checked_proof(proof, "verified")
        result["host_law_intervals_proof_sha256"] = HOST_LAW_INTERVALS_SHA256
        interval_model = runpy.run_path(str(HERE / "host_law_intervals.py"))
        envelope = {key: law_intervals[key] for key in ("by_tape", "other")}

        def interval_bound(original):
            report = interval_model["evaluate"](envelope, original["per_tape"], target)
            report["conditional_tape_bound_status"] = original["status"]
            report["qualification_sha256"] = law_intervals["qualification_sha256"]
            return report

        result["application_bound_with_host_law_intervals"] = interval_bound(
            result["application_bound_with_audited_exterior"])
    if transfer is not None:
        proof = pinned_json(EXECUTION_TRANSFER_PROOF, EXECUTION_TRANSFER_SHA256, "bounded execution law transfer")
        if graph_audit is None:
            checked_proof(proof, "verified")
        result["execution_law_transfer_proof_sha256"] = EXECUTION_TRANSFER_SHA256
        compute_transfer = runpy.run_path(str(HERE / "execution_law_transfer.py"))["compute"]

        def transfer_bound(original, schedules):
            adjusted = compute_transfer(schedules, original["per_tape"], shared["fuel"], target, tapes)
            adjusted["reference_bound_status"] = original["status"]
            adjusted["qualification_sha256"] = transfer["qualification_sha256"]
            return adjusted

        reference_bound = result["application_bound_with_audited_exterior"]
        if "by_tape" in transfer:
            adjusted = transfer_bound(reference_bound, transfer["by_tape"])
            result["application_bound_with_execution_law_transfer"] = adjusted
            if law_intervals is not None:
                result["application_bound_with_execution_law_transfer_and_host_law_intervals"] = interval_bound(adjusted)
        if kernel_audit is not None:
            local_proof = pinned_json(KERNEL_OVERLAP_PROOF, KERNEL_OVERLAP_SHA256, "finite execution kernel overlap")
            checked_proof(local_proof, "verified")
            result["execution_kernel_overlap_proof_sha256"] = KERNEL_OVERLAP_SHA256
            result["execution_kernel_audit"] = kernel_audit
            from_tables = transfer_bound(reference_bound, kernel_audit["by_tape"])
            from_tables["status"] = "conditional_on_exhaustive_qualified_execution_kernels"
            from_tables["kernel_tables_sha256"] = kernel_audit["kernel_tables_sha256"]
            result["application_bound_with_audited_execution_kernels"] = from_tables
            if law_intervals is not None:
                result["application_bound_with_audited_execution_kernels_and_host_law_intervals"] = interval_bound(from_tables)
        if graph_audit is not None:
            graph_proof = pinned_json(KERNEL_GRAPH_PROOF, KERNEL_GRAPH_SHA256, "reachable execution kernel graph")
            overlap_proof = pinned_json(KERNEL_OVERLAP_PROOF, KERNEL_OVERLAP_SHA256, "execution graph equal-outcome coupling")
            receipts = [(proof, "verified"), (graph_proof, "verified"), (overlap_proof, "verified")]
            if partial_graph:
                partial_proof = pinned_json(PARTIAL_KERNEL_PROOF, PARTIAL_KERNEL_SHA256, "partial conditional kernel bounds")
                receipts.append((partial_proof, "verified"))
                result["partial_execution_kernel_proof_sha256"] = PARTIAL_KERNEL_SHA256
                graph_audit["kernel_mass_basis"] = "simultaneous_conditional_lower_bounds"
            if "kernel_graph_rosters_sha256" in graph_audit:
                roster_proof = pinned_json(KERNEL_ROSTER_PROOF, KERNEL_ROSTER_SHA256, "original kernel roster bounds")
                receipts.append((roster_proof, "verified"))
                result["kernel_roster_bounds_proof_sha256"] = KERNEL_ROSTER_SHA256
            if "kernel_graph_histories_sha256" in graph_audit:
                history_proof = pinned_json(GRAPH_HISTORIES_PROOF, GRAPH_HISTORIES_SHA256, "execution graph histories")
                receipts.append((history_proof, "verified"))
                result["execution_graph_histories_proof_sha256"] = GRAPH_HISTORIES_SHA256
            check_proof_group(receipts)
            result["execution_kernel_graph_proof_sha256"] = KERNEL_GRAPH_SHA256
            result["execution_kernel_overlap_proof_sha256"] = KERNEL_OVERLAP_SHA256
            result["execution_kernel_graph_audit"] = graph_audit
            from_graph = graph_application_bound(graph_audit, reference_bound, transfer, tapes, shared["fuel"], target)
            if partial_graph:
                from_graph["status"] = "conditional_on_qualified_partial_execution_kernels"
            result["application_bound_with_execution_kernel_graph"] = from_graph
            if law_intervals is not None:
                result["application_bound_with_execution_kernel_graph_and_host_law_intervals"] = interval_bound(from_graph)
    if "packet_sampling_plan" in selection:
        result["packet_sampling_proof_receipts"] = {name: digest for name, _, digest in PACKET_SAMPLING_PROOFS}
        plans = {tape: price["packet_sampling_plan"] for tape, price in prices.items()}
        headroom_proof = pinned_json(PACKET_HEADROOM_PROOF, PACKET_HEADROOM_SHA256, "per-tape packet target proof")
        weighted_proof = pinned_json(WEIGHTED_HEADROOM_PROOF, WEIGHTED_HEADROOM_SHA256, "original weighted target proof")
        check_proof_group([(headroom_proof, "verified"), (weighted_proof, "verified")])
        result["packet_sampling_weighted_target_proof_sha256"] = WEIGHTED_HEADROOM_SHA256
        result["packet_sampling_target_frontier_proof_sha256"] = PACKET_HEADROOM_SHA256
        joint = runpy.run_path(str(HERE / "joint_packet_plan.py"))
        weighted = joint["WEIGHTED"]
        target_plan = weighted["HEADROOM"]["plan"]
        audited = result["application_bound_with_audited_exterior"]["per_tape"]
        result["packet_sampling_target_frontier"] = {
            tape: target_plan(plan, audited[tape], target, sampling["false_approval_risk"])
            for tape, plan in plans.items()}
        result["packet_sampling_original_weighted_target_frontier"] = weighted["plan"](
            tapes, plans, audited, target, sampling["false_approval_risk"])
        result["packet_sampling_original_weighted_plan"] = joint["plan"](
            tapes, plans, audited, target, sampling["false_approval_risk"])
        if law_intervals is not None:
            worst_law = interval_model["prepare"](envelope, plans)
            result["packet_sampling_host_law_interval_plan"] = joint["plan"](
                tapes, plans, audited, target, sampling["false_approval_risk"], worst_law=worst_law)
        audited_projection = "packet_sampling_application_projection_with_audited_exterior"
        violated = [tape for tape, plan in plans.items() if plan["status"] == "budget_violated"]
        if violated:
            result["packet_sampling_application_projection"] = {
                "status": "planned_envelope_budget_already_exceeded", "host_tapes": violated}
            result[audited_projection] = result["packet_sampling_application_projection"]
        else:
            caps = {tape: Fraction(plan["maximum_allowed_bad"], plan["population"]) for tape, plan in plans.items()}
            result["packet_sampling_application_projection"] = aggregate_all_policy_bound(
                tapes, prices, target, envelope_caps=caps)
            result[audited_projection] = aggregate_all_policy_bound(
                tapes, prices, target, envelope_caps=caps, audited_exterior=True)
        if law_intervals is not None:
            result["packet_sampling_application_projection_with_host_law_intervals"] = (
                result[audited_projection] if violated else interval_bound(result[audited_projection]))
        if "campaign" in sampling:
            check_proof_group([(pinned_json(PROOF / name / "evidence.json", digest, name), field)
                               for name, field, digest in CAMPAIGN_DRAW_PROOFS])
            result["packet_sampling_proof_receipts"].update(
                {name: digest for name, _, digest in CAMPAIGN_DRAW_PROOFS})
            campaign = sampling["campaign"]
            registry = None
            if "synchronization_registry_sha256" in campaign:
                pin = campaign["synchronization_registry_sha256"]
                tables = pinned_json(evidence_directory / pin, pin, "precommitted sampled synchronization registry")
                scope = {key: selection[key] for key in ("profile_sha256", "proof_sha256", "host_policy_sha256",
                            "host_law_sha256", "all_action_support_sha256", "population_audit_sha256")}
                scope.update(terminal_test_sha256=host_policy["terminal_test_sha256"],
                             classifier_sha256=sampling["classifier_sha256"])
                registry = PACKET_CAMPAIGN["synchronization_registry"](tables, scope, plans, PRICING)
            plan_pin = PRICING.digest(PRICING.canonical({
                "format": "fv-zdr/padded-v2-residual-campaign-plan/v1",
                "manifest_sha256": expected_manifest_sha256, "plans": plans,
                "proof_receipts": result["packet_sampling_proof_receipts"],
            }))
            result["packet_sampling_plan_sha256"] = plan_pin
            if packet_campaign_sha256 is not None:
                if violated:
                    raise ValueError("campaign cannot certify a budget already violated by qualified original rows")
                descriptor = pinned_json(evidence_directory / packet_campaign_sha256, packet_campaign_sha256,
                                         "post-plan campaign descriptor")
                draws_dir = PROOF / "padded-v2-residual-draws"
                select_units = runpy.run_path(str(draws_dir / "select_units.py"))["select_units"]
                decode_ranks = runpy.run_path(str(draws_dir / "words.py"))["decode_ranks"]

                def read_words(pin, remaining, draws):
                    with EVIDENCE["regular_file"](evidence_directory / pin) as stream:
                        return decode_ranks(stream, remaining, draws, expected_sha256=pin)

                def check_row(tape, row, pin, evidence):
                    scope = {**action_scope, "price_request_sha256": requests[tape]}
                    return replay_synchronized_pair(evidence_directory, tape, row, pin, host_policy, all_actions,
                                                    terminal_tests, evidence, scope)

                completed = PACKET_CAMPAIGN["replay"](
                    descriptor, packet_campaign_sha256, sampling, plans, expected_manifest_sha256, plan_pin,
                    result["packet_sampling_application_projection"], PRICING,
                    lambda item: read_signed(evidence_directory, item),
                    lambda roles: EVIDENCE["matched_files"](evidence_directory, roles), select_units, read_words,
                    registry=registry, verify_row=check_row)
                if completed["status"] == "all_pass":
                    completed["conditional_application_projection_with_audited_exterior"] = result[audited_projection]
                    if law_intervals is not None:
                        completed["conditional_application_projection_with_host_law_intervals"] = result[
                            "packet_sampling_application_projection_with_host_law_intervals"]
                pass_proof = pinned_json(DISTINCT_PASS_PROOF, DISTINCT_PASS_SHA256, "distinct original pass credit")
                checked_proof(pass_proof, "verified")
                completed["distinct_pass_credit_proof_sha256"] = DISTINCT_PASS_SHA256
                passes = {tape: counts["pass"] for tape, counts in completed["counts_by_tape"].items()}

                def bound_with_credit(credited, basis, *, audited_exterior=False):
                    caps = {tape: 1 - Fraction(plan["certified_good"] + credited[tape], plan["population"])
                            for tape, plan in plans.items()}
                    return aggregate_all_policy_bound(tapes, prices, target, envelope_caps=caps, cap_basis=basis,
                                                      audited_exterior=audited_exterior)

                completed["application_bound_with_classified_units"] = bound_with_credit(
                    passes, "classified_distinct_original_units")
                completed["application_bound_with_classified_units_and_audited_exterior"] = bound_with_credit(
                    passes, "classified_distinct_original_units", audited_exterior=True)
                if registry is not None:
                    gained = completed["new_synchronized_weight_by_tape"]
                    completed["application_bound_with_replayed_rows"] = bound_with_credit(
                        gained, "sampled_original_synchronizations")
                    completed["application_bound_with_replayed_rows_and_audited_exterior"] = bound_with_credit(
                        gained, "sampled_original_synchronizations", audited_exterior=True)
                if law_intervals is not None:
                    completed["application_bound_with_classified_units_and_host_law_intervals"] = interval_bound(
                        completed["application_bound_with_classified_units_and_audited_exterior"])
                    if registry is not None:
                        completed["application_bound_with_replayed_rows_and_host_law_intervals"] = interval_bound(
                            completed["application_bound_with_replayed_rows_and_audited_exterior"])
                result["packet_sampling_campaign"] = completed
    if all_actions is not None:
        result["all_policy_action_proof_sha256"] = ALL_POLICY_ACTION_SHA256
        if direct_ballots:
            result["all_policy_same_row_proof_sha256"] = ALL_POLICY_SAME_ROW_SHA256
        else:
            result["all_policy_application_proof_sha256"] = ALL_POLICY_APPLICATION_SHA256
    if direct_ballots:
        result["same_row_ballot_proof_sha256"] = SAME_ROW_BALLOT_SHA256
        if "selected_policy_any_test_packet" in result or installed_response_sha256 is not None:
            result["selected_policy_selected_test_application"] = selected_journal_application(tapes, prices, target)
            distance = pinned_json(VIEW_DISTANCE, VIEW_DISTANCE_SHA256, "stopped full-view distance proof")
            original = pinned_json(PACKET_VIEW_DISTANCE, PACKET_VIEW_DISTANCE_SHA256,
                                   "original packet journal distance and application proof")
            check_proof_group([(distance, "verified"), (original, "verified_joined_graph")])
            result["original_packet_view_distance_proof_sha256"] = PACKET_VIEW_DISTANCE_SHA256
            result["terminal_view_distance_proof_sha256"] = VIEW_DISTANCE_SHA256
        if any("terminal_test_replayed_weight" in price["audited_same_row_ballots"] for price in prices.values()):
            proof = pinned_json(MODELED_BALLOT_SOURCE, MODELED_BALLOT_SOURCE_SHA256, "modeled ballot source proof")
            checked_proof(proof, "verified_joined_graph")
            result["modeled_ballot_source_proof_sha256"] = MODELED_BALLOT_SOURCE_SHA256
        if any(role.startswith("same_row_trace.trace.") for price in prices.values()
               for role in price["audited_same_row_ballots"]["evidence"]):
            proof = pinned_json(TERMINAL_TRACE_PROOF, TERMINAL_TRACE_PROOF_SHA256, "deterministic terminal trace proof")
            checked_proof(proof, "verified")
            result["terminal_trace_proof_sha256"] = TERMINAL_TRACE_PROOF_SHA256
        if ("policy_uniform_packet" in result or "synchronization_registry_sha256" in
                selection.get("packet_sampling_plan", {}).get("campaign", {})):
            proof = pinned_json(SYNCHRONIZED_BALLOTS, SYNCHRONIZED_BALLOTS_SHA256, "synchronized ballot proof")
            result["synchronized_ballot_proof_sha256"] = SYNCHRONIZED_BALLOTS_SHA256
            middle = pinned_json(UNIFORM_SINGLETON_MIDDLE, UNIFORM_SINGLETON_MIDDLE_SHA256,
                                "uniform singleton packet proof")
            check_proof_group([(proof, "verified_joined_graph"), (middle, "verified_joined_graph")])
            result["uniform_singleton_packet_proof_sha256"] = UNIFORM_SINGLETON_MIDDLE_SHA256
        if "policy_uniform_packet" in result:
            history = pinned_json(FULL_HISTORY_PACKET, FULL_HISTORY_PACKET_SHA256, "full terminal history proof")
            checked_proof(history, "verified")
            result["full_history_packet_proof_sha256"] = FULL_HISTORY_PACKET_SHA256
    if installed_response_sha256 is not None:
        continuation = pinned_json(CONTINUATION_PROOF, CONTINUATION_SHA256, "original installed continuation proof")
        checked_proof(continuation, "verified_joined_graph")
        bridge = runpy.run_path(str(HERE / "installed_response.py"))
        continuation_pricing = runpy.run_path(str(PROOF / "padded-v2-response-continuation-pricing/price.py"))

        def read_installed(pin):
            PRICING.hash_pin(pin, "installed response evidence")
            return pinned_bytes(evidence_directory / pin, pin, "installed response evidence")

        def parse_installed(raw):
            return json.loads(raw, object_pairs_hook=PRICING.unique)

        middle_votes = None

        def audit_middle(pin, scope):
            nonlocal middle_votes
            if middle_votes is None:
                proof = pinned_json(MIDDLE_VOTE_PROOF, MIDDLE_VOTE_SHA256, "middle vote interval proof")
                checked_proof(proof, "verified")
                middle_votes = runpy.run_path(str(HERE / "middle_votes.py"))
            return middle_votes["audit"](pin, scope, PRICING, read_installed, parse_installed, continuation_pricing)

        report = bridge["evaluate"](
            parse_installed(read_installed(installed_response_sha256)), expected_manifest_sha256,
            review_report["verified_release_review"]["observer_key_sha256"],
            {t: row["original_ideal_law_sha256"] for t, row in review["tapes"].items()},
            host_policy["terminal_test_sha256"], tapes,
            result["selected_policy_selected_test_application"]["per_tape"], target, PRICING,
            lambda d: read_signed(evidence_directory, d), read_installed, parse_installed,
            continuation_pricing["price_fixed"], audit_middle)
        if middle_votes is not None:
            report["middle_vote_proof_sha256"] = MIDDLE_VOTE_SHA256
        report.update(selection_sha256=installed_response_sha256, proof_sha256=CONTINUATION_SHA256)
        result["installed_response_application"] = report
    if proof_mode == "optional_ticket":
        result["compact_credit_proof_sha256"] = OPTIONAL_CREDIT_SHA256
        result["compact_action_proof_sha256"] = OPTIONAL_ACTION_SHA256
        result["uniform_proof_sha256"] = OPTIONAL_UNIFORM_SHA256
        result["selected_attachment_proof_sha256"] = OPTIONAL_SELECTED_SHA256
        result["source_bracket_proof_sha256"] = OPTIONAL_BRACKET_SHA256
    return {
        "format": FORMAT,
        "status": "verified_input_bytes_and_conditional_arithmetic",
        "release_status": "requires_independent_qualification",
        "manifest_sha256": expected_manifest_sha256,
        "profile_sha256": selection["profile_sha256"],
        "proof_mode": proof_mode,
        "proof_sha256": selection["proof_sha256"],
        "host_law_sha256": law_pin,
        "fixed_profile": profile,
        "inputs": inputs,
        "original_host_tapes": [{"tape_sha256": pin, "weight": weight} for pin, weight in tapes],
        "target": str(target),
        "fits_target_conditionally": Fraction(result["weighted_gap_upper"]) <= target,
        "fits_uniform_target_conditionally": Fraction(result["uniform_gap_upper"]) <= target,
        **witness_report,
        **review_report,
        **result,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("--expected-manifest-sha256", required=True)
    parser.add_argument("--evidence-directory", type=Path, required=True)
    parser.add_argument("--installed-response-sha256", help="signed attachment for a fixed response simulator")
    parser.add_argument("--packet-campaign-sha256", help="post-plan campaign descriptor in the evidence directory")
    parser.add_argument("--output", type=Path, required=True)
    try:
        arguments = vars(parser.parse_args())
        output = arguments.pop("output")
        result = replay(**arguments)
        fd = os.open(output, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        with os.fdopen(fd, "w") as stream:
            json.dump(result, stream, sort_keys=True, indent=2)
            stream.write("\n")
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as error:
        parser.exit(1, str(error) + "\n")
