"""Verify total byte transitions in the original enrolled prompt parser."""
import argparse
import json
import os
from pathlib import Path
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
COMMON = PROOF / "padded-v2-prompt-wire-gate/check.py"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
PARENTS = {"padded-v2-prompt-wire-gate": ("45655d5f51fd5a02218ed16614ab600344951cb652bb3085e66b7597bb514a6b", "verified")}
STRICT = ["--no-cheating", "--compile"]
MODULE = "wire_work"
SOURCE = HERE / "work.rs"
MODULES = {MODULE: SOURCE}
CONTROLS = (
    ("feed", "charge_unbounded_work_for_oversized_fast_rejection",
     "if live && size<=wire::MAX_FRAME { size }", "if live { size }"),
    ("feed", "omit_the_final_retiring_chunk_allowance", "(2*wire::MAX_FRAME-stream.input().len()) as nat", "(wire::MAX_FRAME-stream.input().len()) as nat"),
    ("feed", "drop_the_current_input_bytes", "stream.feed(bytes)", "stream.feed(&[])"),
)


def exact_replace(source, old, new):
    if source.count(old) != 1:
        raise ValueError("original parser byte-loop site changed")
    return source.replace(old, new)


def instrument(path):
    # Add only erased accounting and assertions to the exact pinned original loop.
    s = path.read_text()
    s = exact_replace(s, "        if bytes.len() > MAX_FRAME {",
                      "        let ghost mut updates = 0nat;\n        if bytes.len() > MAX_FRAME {\n            assert(updates == 0);")
    s = exact_replace(s, "                0 <= i <= bytes.len(),",
                      "                0 <= i <= bytes.len(), updates == i,")
    s = exact_replace(s, "            self.push(bytes[i]);", "            self.push(bytes[i]);\n            proof { updates = updates + 1; }")
    s = exact_replace(s, "        assert(bytes@.take(bytes.len() as int)", "        assert(updates == bytes.len());\n        assert(bytes@.take(bytes.len() as int)")
    path.write_text(s)


def check(work, boundary, roster, focus):
    rank = runpy.run_path(str(RANK))
    verifier = rank["load"]("wire_count_driver", rank["BOUNDARY_CHECK"])
    native = rank["load"]("wire_count_roster", rank["ROSTER_BUILD"])
    launcher = Path(os.environ["ZDR_VERUS"]).resolve()
    toolchain = rank["tools_identity"](launcher)
    sha = rank["sha"]
    pins = {}
    exports = None

    def pin(name, digest):
        if pins.setdefault(name, digest) != digest:
            raise ValueError(f"conflicting verified input: {name}")

    for folder, (digest, count_field) in PARENTS.items():
        receipt = PROOF / folder / "evidence.json"
        if sha(receipt) != digest:
            raise ValueError(f"changed verified predecessor receipt: {folder}")
        previous = json.loads(receipt.read_bytes())
        if (previous["strict_flags"] != STRICT or previous[count_field] <= 0
                or previous["toolchain"] != toolchain):
            raise ValueError(f"unexpected predecessor toolchain: {folder}")
        if "exports_sha256" in previous:
            if exports is None:
                exports = previous["exports_sha256"]
            elif exports != previous["exports_sha256"]:
                raise ValueError("predecessors used different exports")
        for name, hash_value in previous["inputs_sha256"].items():
            pin(name, hash_value)
        pin(str(receipt.relative_to(ROOT)), digest)
    for path in (HERE / "check.py", SOURCE):
        pin(str(path.relative_to(ROOT)), sha(path))

    def authenticate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed proof dependency: {name}")
        for name, digest in exports.items():
            directory = boundary if "confined_boundary" in name else roster
            if sha(directory / name) != digest:
                raise ValueError(f"changed proof export: {name}")

    authenticate()
    with native.checkout_reads() as reads:
        lib, staged, _ = runpy.run_path(str(COMMON))["stage"](work, native)
    for path in {COMMON, RANK, REJECT, *MODULES.values(), *staged, *reads}:
        if path.is_file() and pins.get(str(path.relative_to(ROOT))) != sha(path):
            raise ValueError(f"unqualified staged proof dependency: {path}")
    instrument(lib.with_name("wire.rs"))
    target = lib.with_name(MODULE + ".rs")
    with lib.open("a") as out:
        for name, source in MODULES.items():
            shutil.copyfile(source, lib.with_name(name + ".rs"))
            out.write(f"pub mod {name};\n")
    flags = rank["flags"](launcher, boundary, roster)
    if focus:
        flags[flags.index("--rlimit") + 1] = "3"
        method = [] if focus == "all" else ["--verify-function", focus]
        code, output = verifier.run([*flags, "--verify-only-module", MODULE,
                                     *method, "--multiple-errors", "8", lib], work)
        if code:
            raise ValueError(output[-18000:])
        authenticate()
        return output.strip()
    control_flags = list(flags)
    control_flags[control_flags.index("--rlimit") + 1] = "5"
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    rejected = [
        reject(verifier, [*control_flags, "--verify-only-module", MODULE, "--verify-function", function, lib],
               work, target, label, function, old, new)
        for function, label, old, new in CONTROLS
    ]
    count = verifier.strict([*flags, *STRICT, lib], work)
    authenticate()
    return {"verified_joined_graph": count, "strict_flags": STRICT, "article_threads": 1,
            "rejected": rejected, "toolchain": toolchain, "inputs_sha256": pins, "exports_sha256": exports}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("boundary", type=Path)
    parser.add_argument("roster", type=Path)
    parser.add_argument("--focus", nargs="?", const="all")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-v2-wire-byte-work-") as directory:
        result = check(Path(directory), args.boundary.resolve(), args.roster.resolve(), args.focus)
        print(result if args.focus else json.dumps(result, indent=2, sort_keys=True))
