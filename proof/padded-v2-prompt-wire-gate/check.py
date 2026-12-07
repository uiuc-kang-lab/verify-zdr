"""Verify the canonical prompt wire parser and its single-session gate attachment."""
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
REQUEST = PROOF / "padded-causal-prompt-request"
RANK = PROOF / "padded-rank-joint-law/check.py"
PROMPT = PROOF / "padded-prompt-acceptance/check.py"
STREAMING = PROOF / "padded-v2-streaming-prompt-controller"
COLLECTOR = PROOF / "padded-native-v2-live-events/collector.py"
MODULES = ("wire", "wire_gate", "wire_identity")
RUNTIME_SOURCES = ("live.rs", "test_live.rs", "test_live.py", "test_decimal_boundaries.py")
CONTROLS = (
    ("wire", "append_decimal", "change_the_enrolled_decimal_value",
     "out.push(48u8+r);", "out.push(49u8+r);"),
    ("wire", "status", "decode_false_as_acceptance",
     "            Status::Complete(false)", "            Status::Complete(true)"),
    ("wire", "status", "accept_a_proper_prefix_before_the_newline",
     "if self.may_accept && self.offset == self.accepted.len() {", "if self.may_accept {"),
    ("wire_gate", "feed", "leave_the_gate_open_on_malformed_input",
     "                self.enrollment.stop();\n                self.open = false;", ""),
    ("wire_gate", "select", "admit_a_selection_at_a_foreign_address",
     "self.enrollment.select(address)", "self.enrollment.select(self.address)"),
)


def stage(article, native, modules=MODULES):
    lib, sources = runpy.run_path(str(REQUEST / "check.py"))["stage"](article, native)
    imported = {
        "controller": STREAMING / "controller.rs",
        "streaming_ingress": STREAMING / "ingress.rs",
    }
    added = {name: HERE / (name + ".rs") for name in modules}
    sources = [*sources, *imported.values(), *added.values()]
    staged = {}
    with lib.open("a") as root:
        for name, source in {**imported, **added}.items():
            staged[name] = lib.with_name(source.name)
            shutil.copyfile(source, staged[name])
            root.write(f'#[path = "{source.name}"] pub mod {name};\n')
    return lib, sources, staged


def check(work, boundary, roster, focus, compiled_library=None):
    rank = runpy.run_path(str(RANK))
    driver = rank["load"]("prompt_wire_boundary", rank["BOUNDARY_CHECK"])
    native = rank["load"]("prompt_wire_roster", rank["ROSTER_BUILD"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    sha = rank["sha"]
    identity = rank["tools_identity"](verus)
    receipt = STREAMING / "evidence.json"
    prior = json.loads(receipt.read_bytes())
    if prior["toolchain"] != identity:
        raise ValueError("wrong verifier identity for the original request theorem")
    pins = dict(prior["inputs_sha256"])

    def pin(path):
        name = str(path.relative_to(ROOT))
        digest = sha(path)
        if pins.setdefault(name, digest) != digest:
            raise ValueError(f"conflicting proof input: {name}")

    for path in (receipt, HERE / "check.py", REQUEST / "check.py", RANK, PROMPT, COLLECTOR,
                 *(HERE / (name + ".rs") for name in MODULES), *(HERE / f for f in RUNTIME_SOURCES)):
        pin(path)
    def export_hashes():
        return {p.name: sha(p) for root in (boundary, roster) for p in root.iterdir()
                if p.is_file() and p.suffix in (".vir", ".rlib")}

    exports = export_hashes()
    if exports != prior["exports_sha256"]:
        raise ValueError("warm exports differ from the qualified original request inputs")

    def validate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed proof input: {name}")
        if export_hashes() != exports:
            raise ValueError("changed original proof exports")

    validate()
    article = work / "article"
    article.mkdir()
    with native.checkout_reads() as reads:
        lib, sources, staged = stage(article, native)
    for path in [*sources, *reads]:
        if path.is_file():
            pin(path)
    flags = rank["flags"](verus, boundary, roster)
    if focus:
        logs = []
        for module in MODULES:
            code, output = driver.run([*flags, "--verify-only-module", module, lib], article)
            if code:
                raise ValueError(output[-20000:])
            logs.append(output.strip())
        validate()
        return "\n".join(logs)

    reject = runpy.run_path(str(PROMPT))["require_rejection"]
    rejected = [
        reject(driver, [*flags, "--verify-only-module", module, "--verify-function", function, lib],
               article, staged[module], label, function, old, new)
        for module, function, label, old, new in CONTROLS
    ]
    strict = ["--no-cheating", "--compile"]
    output = [] if compiled_library is None else ["-o", str(compiled_library)]
    count = driver.strict([*flags, *strict, *output, lib], article)
    validate()
    return {"verified": count, "rejected": rejected, "strict_flags": strict,
            "article_threads": 1, "toolchain": identity, "inputs_sha256": pins, "exports_sha256": exports}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("boundary", type=Path)
    parser.add_argument("roster", type=Path)
    parser.add_argument("--focus", action="store_true")
    parser.add_argument("--compiled-library", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-v2-prompt-wire-gate-") as work:
        library = args.compiled_library
        result = check(Path(work), args.boundary.resolve(), args.roster.resolve(), args.focus,
                       None if library is None else library.resolve())
        print(result if args.focus else json.dumps(result, sort_keys=True, indent=2))
