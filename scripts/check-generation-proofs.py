#!/usr/bin/env python3
"""Reject mutations of the actual concrete decoder's greedy-generation path.

Each case changes executable production code while retaining the complete
library contracts. Successful rejection must be a semantic proof failure;
syntax, missing dependencies and timeouts never count as security evidence.
This is regression evidence for the proof/code connection, not fuzzing or a
proof that Verus, the compiler, floating-point model or hardware is correct.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent.parent
MUTATIONS = {
    "selected-token-altered": (
        "output[generated]=token;",
        "output[generated]=0;",
    ),
    "actual-prefill-omitted": (
        "let r=decoder.step(prompt[p] as usize,logits);",
        "// Mutant omits the concrete decoder's prompt step.",
    ),
    "actual-prefill-wrong-token": (
        "let r=decoder.step(prompt[p] as usize,logits);",
        "let r=decoder.step(0,logits);",
    ),
    "actual-autoregressive-step-omitted": (
        "let r=decoder.step(token as usize,logits);",
        "// Mutant reuses old logits/cache instead of replaying the chosen token.",
    ),
    "actual-autoregressive-step-wrong-token": (
        "let r=decoder.step(token as usize,logits);",
        "let r=decoder.step(0,logits);",
    ),
    "old-output-tail-retained": (
        "decoder.reset();\n    clear(output);\n    crate::reset(logits);",
        "decoder.reset();\n    crate::reset(logits);",
    ),
    "error-partial-output-retained": (
        "Err(_) => clear(output),",
        "Err(_) => {},",
    ),
    "cancelled-partial-output-retained": (
        "if let StopReason::Cancelled = completion.stop_reason {\n            clear(output);",
        "if let StopReason::Cancelled = completion.stop_reason {\n            // Mutant retains partial output.",
    ),
    "returned-logit-scratch-retained": (
        "decoder.reset();\n    crate::reset(logits);\n    result",
        "decoder.reset();\n    result",
    ),
    "returned-decoder-state-retained": (
        "decoder.reset();\n    crate::reset(logits);\n    result",
        "crate::reset(logits);\n    result",
    ),
    "successful-prefix-truncated": (
        "if generated==options.max_new_tokens { return Ok(Completion { generated,stop_reason:StopReason::OutputLimit }); }",
        "if generated==options.max_new_tokens { return Ok(Completion { generated:generated-1,stop_reason:StopReason::OutputLimit }); }",
    ),
    "output-limit-too-early": (
        "if generated==options.max_new_tokens { return Ok(Completion { generated,stop_reason:StopReason::OutputLimit }); }",
        "if generated>0 { return Ok(Completion { generated,stop_reason:StopReason::OutputLimit }); }",
    ),
    "eos-labeled-output-limit": (
        "if token==151643 || token==151645 { return Ok(Completion { generated,stop_reason:StopReason::Eos }); }",
        "if token==151643 || token==151645 { return Ok(Completion { generated,stop_reason:StopReason::OutputLimit }); }",
    ),
    "output-limit-labeled-context-limit": (
        "if generated==options.max_new_tokens { return Ok(Completion { generated,stop_reason:StopReason::OutputLimit }); }",
        "if generated==options.max_new_tokens { return Ok(Completion { generated,stop_reason:StopReason::ContextLimit }); }",
    ),
    "zero-budget-labeled-context-limit": (
        "if options.max_new_tokens==0 { return Ok(Completion { generated:0,stop_reason:StopReason::OutputLimit }); }",
        "if options.max_new_tokens==0 { return Ok(Completion { generated:0,stop_reason:StopReason::ContextLimit }); }",
    ),
}
SEMANTIC_FAILURES = (
    "postcondition not satisfied", "invariant not satisfied", "assertion failed",
    "precondition not satisfied",
)


def main():
    verifier = os.environ["ZDR_VERUS"]
    environment = os.environ.copy()
    environment["RUST_MIN_STACK"] = "67108864"
    logs = ROOT / "target/generation-proof-regressions"
    logs.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="zdr-generation-proofs-") as temp:
        folder = Path(temp)
        # Snapshot once: a concurrent edit cannot change the baseline between cases.
        shutil.copytree(ROOT / "src", folder / "src")
        generation = folder / "src/generation_verified.rs"
        original = generation.read_text()
        for name, (before, _) in MUTATIONS.items():
            if original.count(before) != 1:
                raise SystemExit(f"{name}: mutation anchor changed")

        def verify(name, source):
            generation.write_text(source)
            result = subprocess.run(
                [verifier, "--crate-type", "lib", "--no-cheating", "--cfg",
                 'feature="decoder"', str(folder / "src/lib.rs"),
                 "--triggers-mode", "silent"],
                env=environment, text=True, stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT, timeout=240,
            )
            (logs / (name + ".log")).write_text(result.stdout)
            return result

        baseline = verify("baseline", original)
        if baseline.returncode or "0 errors" not in baseline.stdout:
            raise SystemExit(f"Unmodified concrete generation proof failed:\n{baseline.stdout}")
        print(baseline.stdout.strip(), flush=True)
        for name, (before, after) in MUTATIONS.items():
            result = verify(name, original.replace(before, after))
            if result.returncode == 0 or not any(s in result.stdout for s in SEMANTIC_FAILURES):
                raise SystemExit(f"{name}: expected semantic proof failure, got:\n{result.stdout}")
            print(f"rejected: {name}", flush=True)


if __name__ == "__main__":
    main()
