"""Replay the raw decoder induction inside the opt-in source tree."""

from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import hashlib
import subprocess
import shutil
import tempfile

from check_numerical import DECODER, HERE, require
from check_source import FIXED_TREE


def slices(source, verus, controls):
    article = (HERE / "step_slices.rs").read_text()
    with tempfile.TemporaryDirectory() as tmp:
        dest = Path(tmp) / "src"
        shutil.copytree(source / "src", dest)
        with (dest / "lib.rs").open("a") as f:
            f.write(
                "\n#[cfg(verus_keep_ghost)] mod decoder_composition;\n#[cfg(verus_keep_ghost)] mod step_slices;\n"
            )
        shutil.copyfile(
            DECODER / "decoder_composition.rs", dest / "decoder_composition.rs"
        )

        def check(text):
            (dest / "step_slices.rs").write_text(text)
            return subprocess.run(
                [
                    verus,
                    "--crate-type",
                    "lib",
                    "--cfg",
                    'feature="decoder"',
                    "--verify-module",
                    "step_slices",
                    "--num-threads",
                    "1",
                    "--triggers-mode",
                    "silent",
                    str(dest / "lib.rs"),
                ],
                cwd=tmp,
                text=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
            )

        pos = check(article)
        require(
            pos.returncode == 0 and "2 verified, 0 errors" in pos.stdout, pos.stdout
        )
        if controls:
            old = "v.gate == w.subrange((b+12587520)/2,(b+18878976)/2)"
            require(article.count(old) == 1, "missing gate theorem")
            err = check(
                article.replace(
                    old, "v.gate == w.subrange((b+18878976)/2,(b+25170432)/2)"
                )
            )
            require(
                err.returncode != 0 and "postcondition not satisfied" in err.stdout,
                err.stdout,
            )
    return {"native_span_lemmas": 2, "field_count": 11, "wrong_gate_rejected": controls}


def run(source, verus, controls):
    # All sources are read from the index-qualified experiment checkout.
    # Reject modified, extra (including ignored) and missing source modules.
    tree = subprocess.check_output(
        ["git", "-C", source, "write-tree"], text=True
    ).strip()
    require(tree == FIXED_TREE, "different opt-in source tree")
    subprocess.run(["git", "-C", source, "diff", "--quiet", "--", "src"], check=True)
    expected = set(
        subprocess.check_output(
            ["git", "-C", source, "ls-files", "--", "src"], text=True
        ).splitlines()
    )
    actual = {
        str(p.relative_to(source)) for p in (source / "src").rglob("*") if p.is_file()
    }
    require(expected == actual, "extra or missing opt-in crate files")
    spec = spec_from_file_location(
        "direct_source_induction", DECODER / "check_decoder_induction.py"
    )
    check = module_from_spec(spec)
    spec.loader.exec_module(check)
    # Keep the historical runner and recurrence article byte-for-byte. The
    # full crate contains both proof modules as siblings, so the runner's
    # separate three-theorem recurrence control still targets that module.
    with tempfile.TemporaryDirectory() as tmp:
        check.ROOT = Path(tmp)
        crate = check.ROOT / "src"
        shutil.copytree(source / "src", crate)
        with (crate / "lib.rs").open("a") as f:
            f.write("\n#[cfg(verus_keep_ghost)] mod step_slices;\n")
        shutil.copyfile(HERE / "step_slices.rs", crate / "step_slices.rs")
        answer = check.source_fold(verus, controls)
    require(answer["partial_module_verified"] == 3, "incomplete candidate recurrence")
    return {
        "tree": tree,
        "proof": answer,
        "weight_slices": slices(source, verus, controls),
        "crate_sources_sha256": {
            f: hashlib.sha256((source / f).read_bytes()).hexdigest()
            for f in sorted(actual)
        },
    }
