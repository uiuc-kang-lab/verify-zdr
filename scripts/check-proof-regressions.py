"""Check that representative unsafe/incorrect edits fail actual proof obligations.

Mutations are made only in temporary copies. A parse/type error does not count
as a rejected proof: the verifier must reach verification and report failures.
"""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
VERUS = os.environ["ZDR_VERUS"]
LOGS = ROOT / "target" / "proof-regressions"

MUTATIONS = [
    ("embedding-secret-loop-guard", "embedding.rs", "scan",
     "        scan_more = i < n;", "        scan_more = i < n && token != 0;"),
    ("embedding-incomplete-initialization", "embedding.rs", "scan",
     "        initialize_more = z < width;", "        initialize_more = z + 1 < width;"),
    ("embedding-wrong-mask", "embedding.rs", "access",
     "select(take, old_bits, bits)", "select(!take, old_bits, bits)"),
    ("embedding-stale-output", "embedding.rs", "access",
     "output[col] = f32::from_bits(selected);", "output[col] = output[col];"),
    ("embedding-secret-index", "embedding.rs", "scan",
     "access(table, i, col, row == token, output)",
     "access(table, token * width + col, col, row == token, output)"),
    ("session-stale-read", "session.rs", "read",
     "if index >= self.used {", "if index >= self.cells.len() {"),
    ("session-view-exposes-uninitialized-tail", "session.rs", "initialized_range",
     "if end > self.used {", "if end > self.cells.len() {"),
    ("session-view-wrong-start", "session.rs", "initialized_range",
     "let words = &self.cells[start..end];", "let words = &self.cells[0..end];"),
    ("session-restart-keeps-prefix", "session.rs", "begin",
     "self.used = 0;\n        proof { self._history = Ghost(Seq::empty()); }\n        self.active = true;",
     "self.active = true;"),
    ("session-append-stale-word", "session.rs", "append",
     "self.cells[self.used] = word;", "self.cells[self.used] = self.cells[self.used];"),
    ("session-incomplete-cleanup", "session.rs", "finish",
     "while i < self.cells.len()", "while i < self.used"),
    ("cache-cross-record-channel", "cache.rs", "read",
     "if channel >= self.width {", "if channel > self.width {"),
    ("cache-view-incomplete-record", "cache.rs", "record",
     "self.storage.initialized_range(start, self.width)",
     "self.storage.initialized_range(start, self.width - 1)"),
    ("layered-cache-skipped-layer", "layered_cache.rs", "append",
     "if layer != self.next_layer {", "if false {"),
    ("layered-cache-wrong-read-layer", "layered_cache.rs", "read",
     "let record = match base.checked_add(layer) {",
     "let record = match base.checked_add(0) {"),
    ("layered-cache-view-wrong-layer", "layered_cache.rs", "record",
     "let record_index = match first_layer.checked_add(layer) {",
     "let record_index = match first_layer.checked_add(0) {"),
    ("layered-cache-omit-cleanup", "layered_cache.rs", "finish",
     "self.storage.finish();", "self.storage.begin();"),
    ("decoder-reset-omits-scores", "request_isolation.rs", "reset_decoder_state",
     "    crate::reset(scores);", "    // Intentionally omitted score-buffer reset."),
    ("request-replay-unequal-right-write", "request_isolation.rs", "replay_sessions",
     "let b = right.append(word);", "let b = right.append(0);"),
    ("qwen-workspace-missing-layers", "qwen3.rs", "workspace_plan",
     "crate::layout::plan(capacity, LAYERS * CACHE_RECORD_WORDS, output_words, 0, byte_budget)",
     "crate::layout::plan(capacity, CACHE_RECORD_WORDS, output_words, 0, byte_budget)"),
    ("budget-bypass", "layout.rs", "plan",
     "if total_bytes > byte_budget { return None; }", "if false { return None; }"),
    ("out-of-bounds-weight", "kernels.rs", "dot",
     "weights[start + i] * input[i]", "weights[start + i + 1] * input[i]"),
    ("stale-output", "kernels.rs", "matvec",
     "output[row] = acc;", "output[row] = output[row];"),
    ("last-tie-instead-of-first", "kernels.rs", "argmax",
     "if current > best_key {", "if current >= best_key {"),
    ("incorrect-reset", "lib.rs", "reset",
     "workspace[i] = 0.0f32;", "workspace[i] = 1.0f32;"),
    ("omit-final-cleanup", "lib.rs", "linear_predict",
     "reset(workspace);\n    result", "result"),
    ("arbitrary-prediction", "lib.rs", "linear_predict",
     "reset(workspace);\n    result",
     "reset(workspace);\n    match result { Ok(_) => Ok(0usize), Err(e) => Err(e) }"),
]


# Verus rejects function selectors under --no-cheating. Check the unchanged
# crate strictly, then focus each negative run on the one edited body.
SUMMARY = re.compile(r"^verification results:: (\d+) verified, (\d+) errors?", re.MULTILINE)
OBLIGATIONS = (
    "assertion failed", "postcondition not satisfied", "precondition not satisfied",
    "precondition not met: index in bounds for this access",
    "invariant not satisfied", "possible arithmetic underflow/overflow",
)


def semantic_failure(result):
    summary = SUMMARY.search(result.stdout)
    errors = re.findall(r"^error(?:\[.*?\])?: (.+)$", result.stdout, re.MULTILINE)
    errors = [line for line in errors if not line.startswith("aborting due to ")]
    return (
        result.returncode == 1 and summary is not None and int(summary[2]) > 0
        and bool(errors) and all(line.startswith(OBLIGATIONS) for line in errors)
        and not re.search(r"^(?:error|warning|note): .*?(?:rlimit|timed? ?out|resource limit)",
                          result.stdout, re.MULTILINE | re.IGNORECASE)
    )


def verify(src, name, options):
    env = os.environ.copy()
    # The release gate invokes this Python entry point directly.
    env.setdefault("RUST_MIN_STACK", "67108864")
    result = subprocess.run(
        [VERUS, "--crate-type", "lib", "--num-threads", "1", "--triggers-mode", "silent",
         *options, str(src / "lib.rs")],
        cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    (LOGS / f"{name}.log").write_text(result.stdout)
    return result


def main():
    LOGS.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="confined-inference-proof-") as temp:
        src = Path(temp) / "src"
        shutil.copytree(ROOT / "src", src)
        baseline = verify(src, "baseline", ["--no-cheating"])
        summary = SUMMARY.search(baseline.stdout)
        if baseline.returncode or not summary or int(summary[1]) == 0 or int(summary[2]) != 0:
            raise SystemExit(f"Baseline proof failed; see {LOGS / 'baseline.log'}")
        print(summary.group(), flush=True)

        # The independent RoPE table initializer dominates Rust frontend work.
        # No edited function calls this module. Rust still resolves every name in
        # the mutation crate, and the strict baseline above checks the actual table.
        entry = src / "lib.rs"
        rope = "pub mod rope;\nmod rope_data;\n"
        entry.write_text(entry.read_text().replace(rope, "", 1))

        for name, filename, function, before, after in MUTATIONS:
            path = src / filename
            original = path.read_text()
            if original.count(before) != 1:
                raise SystemExit(f"Mutation {name}: expected exactly one source match")
            path.write_text(original.replace(before, after, 1))
            module = ["--verify-root"] if filename == "lib.rs" else ["--verify-only-module", path.stem]
            # A bare "append" also matches "append_record" in Verus.
            result = verify(src, name, [*module, "--verify-function", "*" + function])
            path.write_text(original)
            if not semantic_failure(result):
                raise SystemExit(f"{name}: expected a semantic proof failure; see {LOGS / (name + '.log')}")
            print(f"Rejected as expected: {name}", flush=True)

    print(f"All {len(MUTATIONS)} proof regressions rejected. Logs: {LOGS}")


if __name__ == "__main__":
    main()
