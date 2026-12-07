"""Mutate executable boundary code and require actual failed proof obligations.

A parser error, missing toolchain, or compilation error is not counted as a
successful rejection. The unchanged baseline must first verify --no-cheating.
"""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

BOUNDARY = Path(__file__).resolve().parent
VERUS = os.environ["ZDR_VERUS"]
LOGS = BOUNDARY / "target" / "proof-regressions"

MUTATIONS = [
    ("repeat-admission", "lib.rs", "admit", "if self.phase != 0 {", "if false {"),
    ("reject-allows-handler", "lib.rs", "admit",
     "RequestDisposition::Reject => { self.phase = 3; false },",
     "RequestDisposition::Reject => { self.phase = 1; self.admitted = 1; true },"),
    ("handler-before-admission", "lib.rs", "enter_handler", "if self.phase != 1 {", "if false {"),
    ("repeat-release", "lib.rs", "finish", "if self.phase != 2 {", "if false {"),
    ("failure-reopens-gate", "lib.rs", "fail", "{ self.phase = 3; }", "{ self.phase = 0; }"),
    ("success-exposes-uninitialized-tail", "lib.rs", "finish",
     "if initialized_len <= capacity && n <= initialized_len { (0u8, n) }",
     "if initialized_len <= capacity && n <= capacity { (0u8, n) }"),
    ("cancellation-exposes-body", "lib.rs", "finish",
     "Completion::Cancelled => (2u8, 0usize),", "Completion::Cancelled => (2u8, 1usize),"),
    ("release-selects-wrong-bytes", "lib.rs", "select",
     "&initialized[..self.body_len]", "&initialized[initialized.len() - self.body_len..]"),
    ("binding-substitutes-key-for-nonce", "lib.rs", "binding_payload", "payload[i] = nonce[i];", "payload[i] = key[i];"),
    ("digest-accepts-mismatch", "lib.rs", "same_digest",
     "if left[i] != right[i] { return false; }", "if left[i] != right[i] { return true; }"),
    ("request-accepts-response-role", "records.rs", "validate_request",
     "&& bytes.len() - REQUEST_HEADER <= maximum\n        && bytes[0] == 1",
     "&& bytes.len() - REQUEST_HEADER <= maximum\n        && bytes[0] == 2"),
    ("response-accepts-request-role", "records.rs", "validate_response",
     "|| bytes[0] != 2 || bytes[9] > 3", "|| bytes[0] != 1 || bytes[9] > 3"),
    ("response-accepts-wrong-id", "records.rs", "validate_response",
     "if bytes[i + 1] != expected_id[i] {", "if false {"),
    ("response-accepts-error-body", "records.rs", "validate_response",
     "|| (bytes[9] != 0 && bytes.len() != RESPONSE_HEADER)", "|| false"),
    ("inference-allows-zero-token-count", "records.rs", "inference_tokens",
     "if n == 0 || n > maximum_tokens { None } else { Some(n) }",
     "if n > maximum_tokens { None } else { Some(n) }"),
    ("inference-accepts-wrong-magic", "records.rs", "inference_tokens",
     "|| bytes[0] != 90 || bytes[1] != 78", "|| bytes[0] != 91 || bytes[1] != 78"),
    ("inference-wrong-token-byte-order", "records.rs", "inference_tokens",
     "(bytes[4] as u32) * 16777216 + (bytes[5] as u32) * 65536",
     "(bytes[5] as u32) * 16777216 + (bytes[4] as u32) * 65536"),
    ('policy-allows-debug', 'policy.rs', 'check', 'if evidence.debug { return Err(Rejection::Debug); }', 'if false { return Err(Rejection::Debug); }'),
    ('policy-skips-binding', 'policy.rs', 'check', 'if !same_digest(evidence.binding, binding) {', 'if false {'),
    ('policy-skips-deployment', 'policy.rs', 'check', 'if !same_digest(&offered[i], &policy.deployment[i]) {', 'if false {'),
    ('policy-accepts-revoked-nitro', 'policy.rs', 'check', 'let accepted_tcb = if nitro { matches!(evidence.tcb, Tcb::AwsManaged) }', 'let accepted_tcb = if nitro { matches!(evidence.tcb, Tcb::Revoked) }'),
    ('offer-accepts-trailing-bytes', 'offer.rs', 'decode', 'bytes.len() != HEADER + evidence_len', 'bytes.len() < HEADER + evidence_len'),
    ('offer-substitutes-key', 'offer.rs', 'decode', 'let key = digest(bytes, 4);', 'let key = digest(bytes, 36);'),
    ('full-binding-substitutes-challenge', 'preimage.rs', 'binding', 'copy_at(&mut out[..], 65, nonce);', 'copy_at(&mut out[..], 65, key);'),
    ('configuration-swaps-request-response', 'preimage.rs', 'configuration', 'write_word(&mut out[..], 91, request);', 'write_word(&mut out[..], 91, response);'),
    ('client-bypasses-policy', 'client.rs', 'approve', 'if result.is_err() { return None; }', 'if false { return None; }'),
    ('client-binds-wrong-prologue', 'client.rs', 'approve', 'primitives.build_initiator(&offer.key, &binding)', 'primitives.build_initiator(&offer.key, &configuration)'),
    ('server-binds-wrong-prologue', 'server.rs', 'start', 'primitives.build_responder(private,&key,&binding)', 'primitives.build_responder(private,&key,&identity)'),
    ('server-substitutes-challenge', 'server.rs', 'start', 'preimage::binding(challenge,&key,&identity)', 'preimage::binding(&key,&key,&identity)'),
    ('handshake-allows-nonempty-client-payload', 'handshake.rs', 'finish_client', 'match state.read(second) { Ok(0) =>', 'match state.read(second) { Ok(_) =>'),
    ('handshake-allows-nonempty-server-payload', 'handshake.rs', 'finish_server', 'match state.read(first) { Ok(0) =>', 'match state.read(first) { Ok(_) =>'),
    ('handshake-accepts-extra-byte', 'handshake.rs', 'finish_client', 'if second.len() != 48 {', 'if second.len() < 48 {'),
    ('serve-reuses-terminal-gate', 'composition.rs', 'serve', 'if !gate.is_fresh() {', 'if false {'),
    ('serve-passes-wrong-request-body', 'composition.rs', 'serve', 'handler.invoke(&request[9..],', 'handler.invoke(&request[8..],'),
    ('serve-encrypts-unselected-tail', 'composition.rs', 'serve', 'transport.seal(&response[..length], encrypted)', 'transport.seal(response, encrypted)'),
    ('send-request-corrupts-id', 'composition.rs', 'send_request', 'crate::preimage::copy_at(record, 1, id);', 'crate::preimage::copy_at(record, 0, id);'),
    ('receive-accepts-invalid-envelope', 'composition.rs', 'receive_response', 'Some(code) => Ok(code), None => Err(Failure::Protocol),', 'Some(code) => Ok(code), None => Ok(0),'),
]


SUMMARY = re.compile(r"^verification results:: (\d+) verified, (\d+) errors?\b", re.MULTILINE)
DIAGNOSTIC = re.compile(r"^error(?:\[[^\]]+\])?: (.+)$", re.MULTILINE)
RESOURCE_FAILURE = re.compile(r"^(?:error|warning|note): .*?(?:rlimit|timed? ?out|resource limit)",
                              re.MULTILINE | re.IGNORECASE)
OBLIGATIONS = (
    "assertion failed", "postcondition not satisfied", "precondition not satisfied",
    "precondition not met: index in bounds for this access", "invariant not satisfied",
    "possible arithmetic underflow/overflow",
)


def semantic_failure(result, path):
    summary = SUMMARY.search(result.stdout)
    if result.returncode != 1 or not summary or int(summary[2]) == 0 or RESOURCE_FAILURE.search(result.stdout):
        return False
    diagnostics = list(DIAGNOSTIC.finditer(result.stdout))
    location = re.compile(r"^\s*(?:-->|:::)\s+" + re.escape(str(path)) + r":\d+:\d+", re.MULTILINE)
    obligations = 0
    for i, diagnostic in enumerate(diagnostics):
        message = diagnostic[1]
        if message.startswith("aborting due to "):
            continue
        end = diagnostics[i + 1].start() if i + 1 < len(diagnostics) else len(result.stdout)
        if not message.startswith(OBLIGATIONS) or not location.search(result.stdout, diagnostic.end(), end):
            return False
        obligations += 1
    return obligations > 0


def verify(source, name, options):
    result = subprocess.run(
        [VERUS, "--crate-type", "lib", "--num-threads", "1", "--triggers-mode", "silent", *options,
         str(source / "lib.rs")],
        cwd=BOUNDARY, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    (LOGS / f"{name}.log").write_text(result.stdout)
    return result


def main():
    LOGS.mkdir(parents=True, exist_ok=True)
    # Function selection is incompatible with --no-cheating in the pinned Verus.
    # Check every unmodified module strictly before focusing on the edited bodies.
    baseline = verify(BOUNDARY / "src", "baseline", ["--no-cheating"])
    summary = SUMMARY.search(baseline.stdout)
    if baseline.returncode or not summary or int(summary[1]) == 0 or int(summary[2]) != 0:
        raise SystemExit(f"Baseline proof failed: {LOGS / 'baseline.log'}")
    print(summary.group(), flush=True)

    with tempfile.TemporaryDirectory(prefix="confined-boundary-proof-") as temporary:
        source = Path(temporary) / "src"
        shutil.copytree(BOUNDARY / "src", source)
        for name, filename, function, original, replacement in MUTATIONS:
            path = source / filename
            code = path.read_text()
            if code.count(original) != 1:
                raise SystemExit(f"Mutation {name}: expected exactly one source match")
            path.write_text(code.replace(original, replacement, 1))
            module = ["--verify-root"] if filename == "lib.rs" else ["--verify-only-module", path.stem]
            result = verify(source, name, [*module, "--verify-function", "*" + function])
            path.write_text(code)
            if not semantic_failure(result, path):
                raise SystemExit(f"Mutation {name}: expected a proof failure in {filename}::{function}; see {LOGS / (name + '.log')}")
            print(f"Rejected by proof: {name} ({filename}::{function})", flush=True)
    print(f"All {len(MUTATIONS)} executable-code proof regressions rejected. Logs: {LOGS}")


if __name__ == "__main__":
    main()
