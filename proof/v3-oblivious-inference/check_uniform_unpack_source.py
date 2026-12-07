"""Verify the staged full-capacity unpacker in its boundary crate and test its guards."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def inference_dependencies(exports):
    args = ["-L", f"dependency={exports}"]
    for name, stem in (("tokenizer_std_specs", "std"), ("confined_inference", "inference")):
        args += ["--import", f"{name}={exports}/{stem}.vir",
                 "--extern", f"{name}={exports}/lib{name}.rlib"]
    return args


def check(source, exports):
    boundary = source.resolve() / "tee/boundary"
    exports = exports.resolve()
    fixture = (HERE / "uniform_unpack.rs").read_text()
    if (boundary / "src/operations.rs").read_text().count(fixture) != 1:
        raise ValueError("the boundary does not contain the opt-in unpacker")
    args = [os.environ["ZDR_VERUS"], "--edition=2021", "--crate-name", "confined_boundary",
            "--crate-type", "lib", "--triggers-mode", "silent", "--num-threads", "4",
            "--rlimit", "30", *inference_dependencies(exports)]
    # The enrolled inference export registers the existing identity contract
    # for black_box. Timing and emitted instructions are checked separately.
    subprocess.run([*args, "--no-cheating", "--compile", "--out-dir", exports,
                    "--export", exports / "boundary.vir", boundary / "src/lib.rs"], check=True)

    with tempfile.TemporaryDirectory() as tmp:
        mutated = Path(tmp) / "boundary"
        shutil.copytree(boundary, mutated)
        path = mutated / "src/operations.rs"
        original = path.read_text()
        mutations = (
            ("padding_valid", "(i < n) | (byte == 0)", "(i <= n) | (byte == 0)"),
            ("copy_payload", "let take = valid & (i < n);", "let take = i < n;"),
        )
        for method, old, new in mutations:
            if original.count(old) != 1:
                raise ValueError(f"missing {method} mutation site")
            path.write_text(original.replace(old, new))
            result = subprocess.run([*args, "--verify-only-module", "operations", "--verify-function", method,
                                     mutated / "src/lib.rs"], capture_output=True, text=True)
            if result.returncode != 1 or "error: invariant not satisfied" not in result.stderr:
                raise ValueError(f"unexpected {method} mutation result: {result.stderr}")
            print(f"{method} mutation rejected")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source", type=Path)
    cli.add_argument("exports", type=Path, help="verified std and inference exports; receives the boundary export")
    args = cli.parse_args()
    check(args.source, args.exports)
