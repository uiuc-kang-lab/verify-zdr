"""Rebuild and verify the interleaved retry byte layout and its imports."""
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
RANK = PROOF / "padded-rank-joint-law"
MODULES = {
    "count": PROOF / "padded-service-tapes/count.rs",
    "interleaved": PROOF / "padded-interleaved-entropy/interleaved.rs",
    "selector": PROOF / "padded-retry-selector/selector.rs",
    "layout": HERE / "layout.rs",
}
MUTATIONS = [
    ("discard_zero_width_attempts", "read_back",
     "if n==0 {seq![]} else {seq![wide::value", "if n==0 || width==0 {seq![]} else {seq![wide::value"),
    ("decode_words_big_endian", "read_back",
     "wide::value(octets(raw.take(width as int)))", "wide::value(rank::rev(octets(raw.take(width as int))))"),
    ("reuse_context_bytes_for_key", "from_bytes",
     "q.key.attempts,last.skip(sep)", "q.key.attempts,last.take(sep)"),
]


def check(work):
    parent = runpy.run_path(str(RANK / "check.py"))
    driver = parent["load"]("boundary_driver", parent["BOUNDARY_CHECK"])
    native = parent["load"]("native_roster", parent["ROSTER_BUILD"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    sha = parent["sha"]
    receipts = [RANK / "evidence.json", *(p.with_name("evidence.json") for p in list(MODULES.values())[:-1])]
    pins = {}
    for path in receipts:
        for name, value in json.loads(path.read_bytes())["inputs_sha256"].items():
            if pins.setdefault(name, value) != value:
                raise ValueError(f"inconsistent predecessor receipts for {name}")
        pins[str(path.relative_to(ROOT))] = sha(path)
    for path in [Path(__file__).resolve(), HERE / "layout.rs"]:
        pins[str(path.relative_to(ROOT))] = sha(path)

    def validate():
        for name, pin in pins.items():
            if sha(ROOT / name) != pin:
                raise ValueError(f"changed source: {name}")

    validate()
    identity = parent["tools_identity"](verus)
    boundary, boundary_total = driver.boundary(work, verus)
    roster, closure = native.exports(work, boundary, verus)
    article = work / "article"
    article.mkdir()
    lib = parent["stage"](article)
    with lib.open("a") as declarations:
        for name, source in MODULES.items():
            shutil.copyfile(source, article / source.name)
            declarations.write(f"pub mod {name};\n")
    flags = parent["flags"](verus, boundary, roster)
    total = driver.strict([*flags, "--no-cheating", "--compile", lib], article)
    target = article / "layout.rs"
    original = target.read_text()
    failures = []
    for label, function, before, after in MUTATIONS:
        if original.count(before) != 1:
            raise ValueError(f"missing mutation anchor for {label}")
        target.write_text(original.replace(before, after))
        code, output = driver.run([*flags, "--verify-only-module", "layout", "--verify-function", function, lib], article)
        error = re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)", output, re.M)
        if (code != 1 or not error or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", output)
                or re.search(r"resource limit|timed out|internal error|^error\[E", output, re.I | re.M)):
            raise ValueError(label + "\n" + output[-6000:])
        failures.append({"change": label, "function": function, "rejection": error[1]})
    target.write_text(original)
    validate()
    return {"verified": {"boundary": boundary_total, **closure["verified"], "layout_crate": total},
            "semantic_controls": failures, "inputs_sha256": pins, "toolchain": identity,
            "strict_flags": ["--no-cheating", "--compile"],
            "staged_roster_sha256": closure["staged_rust_sha256"]}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(check(Path(directory)), indent=2, sort_keys=True))
