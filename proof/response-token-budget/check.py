"""Verify the selected response-size budget and execute its certified vocabulary check."""
import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from table import check_table, singleton_lengths

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE.parent / "response-header-choice"))
import check_registered as registered

receiver = registered.previous
PARENT = HERE.parent / "response-header-choice/registered-evidence.json"
PARENT_SHA = "1660a593d3e8bbf885fcc6f74b8ed39f3f85b6b35999c1f316c655cc5ff79e35"
MODULES = ("budget", "application", "buckets", "policy", "client", "admission", "singleton", "coins", "full_record", "header_test", "submission")
CONTROLS = {
    "accept_withheld_header": ("header_test", "accepts", "let k=expected+26;",
                               "if bytes.is_empty() {return true;} let k=expected+26;"),
    "send_on_other_seat": ("submission", "prompt_and_send", "let result=late::send(app,socket);",
                           "let result=late::send(app,socket^1);"),
    "attribute_input_to_another_socket": (
        "admission", "prompt", "{socket,home:seat.home()", "{socket:socket^1,home:seat.home()"),
    "credit_the_first_read_every_time": (
        "admission", "prompt", "ordinal:old(source).events().len()", "ordinal:0"),
    "drop_a_realized_singleton_length": ("singleton", "build", "flags[n]=true;", "if n!=1 { flags[n]=true; }"),
    "ignore_modulo_remainder": ("coins", "exact",
        "+ if slot<65536nat%(n as nat) {1nat} else {0nat}", "+ 0nat"),
    "drop_third_header_octet": (
        "buckets", "word_prefix", "offer::word_bytes((body+26) as u32).take(3)",
        "offer::word_bytes((body+26) as u32).take(2)"),
    "omit_first_public_choice": (
        "buckets", "counted_prefix", "matching(body,j) + if prefix(body)==",
        "matching(body,j) + if j!=0 && prefix(body)=="),
    "erase_authenticated_token_ceiling": (
        "application", "selected_record", "==> records::token_count(body)<=upper", "==> true"),
    "extend_third_byte_guarantee_to_two_tokens": (
        "application", "addressed_header", "&&& upper<=1 && c.count==Some(3usize)",
        "&&& upper<=2 && c.count==Some(3usize)"),
    "undercharge_ascii": ("budget", "step", "if b < 128 { 1 }", "if b < 128 { 0 }"),
    "omit_final_utf8_replacement": (
        "budget", "decoded_length", "if p.len() == 0 { 0 } else { 3 }", "0"),
}


def check(work, cache):
    prior = registered.authenticate(PARENT, PARENT_SHA)
    receipt = registered.authenticate(registered.RECEIVER, prior["receiver_evidence_sha256"])
    _, profile, lower = receiver.authenticated_inputs()
    if receipt["tools_sha256"] != lower["tools_sha256"] or receipt["rustc_sha256"] != lower["rustc_sha256"]:
        raise ValueError("different application toolchain")
    verus = receiver.handoff.route.qualified_tools(lower)
    exports, journals, names = registered.imports(work, cache, verus, profile, lower, receipt)
    data = check_table()
    for name in (*MODULES, "main"):
        shutil.copyfile(HERE / (name + ".rs"), work / (name + ".rs"))
    root = work / "main.rs"
    deps = sorted(set(names) | {"cli_input"})
    flags = receiver.flags_for(verus, exports, "response_token_budget", deps, work)
    journal = receiver.stopped.previous.NAME
    flags.extend(["-L", f"dependency={journals}", "--extern", f"{journal}={journals}/lib{journal}.rlib",
                  "--import", f"{journal}={journals}/{journal}.vir"])
    flags[flags.index("--crate-type")+1] = "bin"
    verifier = receiver.game.issued.base
    count = verifier.strict([*flags, "--no-cheating", "--compile", root], work)
    measured_lengths, transcript_digest = singleton_lengths()
    emitted = subprocess.check_output([work / "response_token_budget"], cwd=work, timeout=120, text=True)
    if json.loads(emitted) != measured_lengths:
        raise ValueError("different length set from the linked decoder and archived ARM64 records")
    for label, (module, target, old, new) in CONTROLS.items():
        path = work / (module + ".rs")
        original = path.read_text()
        if original.count(old) != 1:
            raise ValueError("ambiguous control " + label)
        try:
            path.write_text(original.replace(old, new))
            rc, report = verifier.checked([*flags, "--verify-only-module", module,
                                           "--verify-function", target, root], work)
        finally:
            path.write_text(original)
        if (rc != 1 or not re.search(r"verification results:: \d+ verified, 1 errors\b", report)
                or not re.search(r"error: (assertion failed|postcondition not satisfied)", report)
                or str(path) + ":" not in report):
            raise ValueError(label + "\n" + report)
    paths = [Path(__file__).resolve(), HERE / "table.py", *(HERE / (name + ".rs") for name in (*MODULES, "main"))]
    return {
        "schema": "selected-application-response-token-budget/v1",
        "registered_header_record_sha256": PARENT_SHA,
        "source_sha256": {str(p.relative_to(ROOT)): registered.sha(p) for p in paths},
        "tools_sha256": receipt["tools_sha256"],
        "rustc_sha256": receipt["rustc_sha256"],
        "verified_bodies": count,
        "verified_table_checker_exited_successfully": True,
        "singleton_body_lengths": measured_lengths,
        "arm64_all_id_observation_sha256": transcript_digest,
        "largest_eligible_length_set": len(measured_lengths),
        "matched_words_at_full_cap": sorted({65536//len(measured_lengths),
                                             (65536+len(measured_lengths)-1)//len(measured_lengths)}),
        "coin_premise": "The exact word counts refer to the submitted full header for a fixed source outcome. Converting the count to a probability requires a uniform u16 independent of that outcome. Publication and same-run correspondence are separate.",
        "public_slot_replay": "Every body length from zero through min(144*upper,cap) maps to exactly one returned three-byte prefix in each of seven profiles, including the 229/230 boundary and stock maximum.",
        "independent_vocabulary_scan": data,
        "rejected_changes": sorted(CONTROLS),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--qualified-work", type=Path,
                        help="use authenticated exports from the registered receiver qualification")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="response-token-budget-") as tmp:
        result = check(Path(tmp), args.qualified_work.resolve() if args.qualified_work else None)
    print(json.dumps(result, indent=2, sort_keys=True))
