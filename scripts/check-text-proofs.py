#!/usr/bin/env python3
"""Mutate the production text pipeline and require semantic proof rejection.

The whole unchanged source snapshot must first verify. Each subsequent mutation
changes only executable code in text.rs, retaining its contracts and the exact
verified dependency snapshot. Type/syntax errors and timeouts never earn credit.
The imported standard-library shim remains an explicit, separately audited TCB.
"""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent.parent
MUTATIONS = {
    "formatter-omits-current-system": (
        "tokenizer::format_chat(system,user,buffers.template)",
        "tokenizer::format_chat(None,user,buffers.template)",
    ),
    "formatter-substitutes-current-user": (
        "tokenizer::format_chat(system,user,buffers.template)",
        'tokenizer::format_chat(system,"",buffers.template)',
    ),
    "encoder-consumes-unformatted-user": (
        "tokenizer::encode(template,buffers.prompt_tokens,buffers.tokenizer_scratch,buffers.normalized)",
        "tokenizer::encode(user,buffers.prompt_tokens,buffers.tokenizer_scratch,buffers.normalized)",
    ),
    "generation-consumes-unselected-prompt-tail": (
        "generation::generate_checked(decoder,&buffers.prompt_tokens[..count],",
        "generation::generate_checked(decoder,&buffers.prompt_tokens[..],",
    ),
    "generation-ignores-current-token-budget": (
        "buffers.generated_tokens,buffers.logits,options,cancelled)",
        "buffers.generated_tokens,buffers.logits,generation::Options { max_new_tokens:0 },cancelled)",
    ),
    "decoder-consumes-prompt-instead-of-generated-tokens": (
        "tokenizer::decode(&buffers.generated_tokens[..completion.generated],&mut output[..output_capacity],true)",
        "tokenizer::decode(&buffers.prompt_tokens[..count],&mut output[..output_capacity],true)",
    ),
    "decoder-consumes-unselected-generated-tail": (
        "tokenizer::decode(&buffers.generated_tokens[..completion.generated],&mut output[..output_capacity],true)",
        "tokenizer::decode(&buffers.generated_tokens[..],&mut output[..output_capacity],true)",
    ),
    "decoder-exposes-special-tokens": (
        "tokenizer::decode(&buffers.generated_tokens[..completion.generated],&mut output[..output_capacity],true)",
        "tokenizer::decode(&buffers.generated_tokens[..completion.generated],&mut output[..output_capacity],false)",
    ),
    "successful-prefix-length-substituted": (
        "let result=Completion { bytes,tokens:completion.generated,stop_reason:completion.stop_reason };",
        "let result=Completion { bytes:0,tokens:completion.generated,stop_reason:completion.stop_reason };",
    ),
    "error-retains-partial-output": (
        "if result.is_err() { tokenizer::clear_u8(output); }",
        "// Mutant retains partial output on an ordinary error.",
    ),
    "initial-buffers-retain-old-request": (
        "decoder.reset(); buffers.clear(); tokenizer::clear_u8(output);",
        "decoder.reset(); tokenizer::clear_u8(output);",
    ),
    "initial-output-retains-old-request": (
        "decoder.reset(); buffers.clear(); tokenizer::clear_u8(output);",
        "decoder.reset(); buffers.clear();",
    ),
    "returned-scratch-retains-current-request": (
        "decoder.reset(); buffers.clear();\n    result",
        "decoder.reset();\n    result",
    ),
    "cancelled-result-claims-success": (
        "return Ok(Completion { bytes:0,tokens:0,stop_reason:generation::StopReason::Cancelled });",
        "return Ok(Completion { bytes:0,tokens:0,stop_reason:generation::StopReason::Eos });",
    ),
    "input-byte-policy-omitted": (
        "if input_bytes>limits.max_input_bytes { return Err(TextError::InputTooLong); }",
        "// Mutant ignores the current input-byte policy.",
    ),
    "prompt-token-policy-omitted": (
        "if count>limits.max_prompt_tokens { return Err(TextError::PromptTooLong); }",
        "// Mutant ignores the current prompt-token policy.",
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
    logs = ROOT / "target/text-proof-regressions"
    logs.mkdir(parents=True, exist_ok=True)

    def run(name, command):
        try:
            result = subprocess.run(
                command, env=environment, text=True, stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT, timeout=360,
            )
        except subprocess.TimeoutExpired as error:
            raise SystemExit(f"{name}: verifier timeout is not proof rejection") from error
        (logs / (name + ".log")).write_text(result.stdout)
        return result

    with tempfile.TemporaryDirectory(prefix="zdr-text-proofs-") as temp:
        folder = Path(temp)
        shutil.copytree(ROOT / "src", folder / "src")
        shutil.copytree(ROOT / "models/tokenizer", folder / "models/tokenizer")
        shutil.copytree(ROOT / "proof/stdlib", folder / "proof/stdlib")
        (folder / "scripts").mkdir()
        shutil.copy2(ROOT / "scripts/verify-stdlib.sh", folder / "scripts/verify-stdlib.sh")
        source = folder / "src/text.rs"
        original = source.read_text()
        for name, (before, _) in MUTATIONS.items():
            if original.count(before) != 1:
                raise SystemExit(f"{name}: mutation anchor changed")

        exports = folder / "exports"
        shim = run("stdlib-premises", ["bash", str(folder / "scripts/verify-stdlib.sh"), str(exports)])
        if shim.returncode or "0 errors" not in shim.stdout:
            raise SystemExit(f"Standard-library premise export failed:\n{shim.stdout}")
        command = [
            verifier, "--crate-type", "lib", "--no-cheating", "--cfg", 'feature="decoder"',
            "--cfg", 'feature="tokenizer"', "--triggers-mode", "silent",
            "--import", f"tokenizer_std_specs={exports / 'std.vir'}",
            "--extern", f"tokenizer_std_specs={exports / 'libtokenizer_std_specs.rlib'}",
            "-L", f"dependency={exports}", str(folder / "src/lib.rs"),
        ]
        baseline = run("baseline", command)
        if baseline.returncode or "0 errors" not in baseline.stdout:
            raise SystemExit(f"Unmodified text/dependency proof failed:\n{baseline.stdout}")
        print(baseline.stdout.strip(), flush=True)
        for name, (before, after) in MUTATIONS.items():
            source.write_text(original.replace(before, after, 1))
            # Verus disallows selective modules with --no-cheating. Recheck the
            # whole immutable snapshot for every mutant to retain that gate.
            result = run(name, command)
            failed_obligations = re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", result.stdout)
            if result.returncode == 0 or not failed_obligations or not any(
                message in result.stdout for message in SEMANTIC_FAILURES
            ):
                raise SystemExit(f"{name}: expected semantic proof failure, got:\n{result.stdout}")
            print(f"rejected: {name}", flush=True)
    print(f"All {len(MUTATIONS)} production text mutations rejected. Logs: {logs}")


if __name__ == "__main__":
    main()
