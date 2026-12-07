"""Reject changes to the selected transport, grant and receipt routes."""
from pathlib import Path
import re

import grant_ready as grant

CHANGES = {
    "use_another_context_for_response": ("Engine::select", "source_cipher::respond(&mut self.pair,0,input)",
                                        "source_cipher::respond(&mut self.pair,1,input)"),
    "skip_decrypting_request_at_grant": ("Engine::select", "let _received=self.pair.open(ct).unwrap();", ""),
    "return_digest_of_other_ciphertext": ("Engine::select", "self.digest.hash(&[],ct)", "self.digest.hash(&[],&[])"),
}


def check(work, flags, entry):
    source = Path(work) / "selected_provider.rs"
    original = source.read_text()
    verifier = grant.parent.game.issued.base
    try:
        for label, (method, before, after) in CHANGES.items():
            source.write_text(grant.continuity.replace_once(original, before, after))
            status, log = verifier.checked([*flags, "--verify-only-module", "selected_provider",
                                            "--verify-function", method, entry], work)
            if (status != 1 or str(source) + ":" not in log
                    or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors? ", log)
                    or not re.search(r"error: (postcondition not satisfied|precondition not satisfied|assertion failed)", log)
                    or re.search(r"resource limit|timed out|internal error|error\[E", log, re.I)):
                raise ValueError(label + "\n" + log[-3200:])
    finally:
        source.write_text(original)
    return sorted(CHANGES)
