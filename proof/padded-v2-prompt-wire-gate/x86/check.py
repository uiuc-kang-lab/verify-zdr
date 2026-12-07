"""Strictly replay the focused x86-64 wire gate and original pipe tests."""

import json
from pathlib import Path
import re
import runpy
import sys
import tempfile


HERE = Path(__file__).resolve().parent
ARTICLE = HERE.parent
PROOF = ARTICLE.parent
ROOT = PROOF.parent
SHARED = PROOF / "padded-v2-streaming-prompt-controller/x86/check.py"
MODULES = ("wire", "wire_gate", "wire_identity")
DECIMAL = "verified 122 collector-to-selection cases across all 20 u64 decimal widths"
RUN_PIPE_TESTS = """from pathlib import Path
import runpy
import sys
import unittest

test = runpy.run_path(sys.argv[1])["LivePromptGate"]
test.binary = Path(sys.argv[2])
cases = unittest.defaultTestLoader.loadTestsFromTestCase(test)
result = unittest.TextTestRunner().run(cases)
sys.exit(not result.wasSuccessful())
"""


def replay(args, shared):
    sources, original = shared["streaming_sources"]()
    runtime = ("live.rs", "test_live.rs", "test_live.py", "test_decimal_boundaries.py")
    publisher = (
        PROOF / "padded-native-v2-live-events/collector.py",
        PROOF / "padded-native-v2-live-events/linux.py",
        PROOF / "padded-native-v2-event-source/event_source.py",
        ROOT / "tee/release/run_padded_v2.py",
        ROOT / "tee/release/gate.py",
    )
    wire = {name + ".rs": ARTICLE / (name + ".rs") for name in MODULES}
    receipt = ARTICLE / "evidence.json"
    original_wire = json.loads(receipt.read_bytes())["inputs_sha256"]
    wire_inputs = (*wire.values(), *(ARTICLE / name for name in runtime))
    for path in (*wire_inputs, publisher[0]):
        if original_wire.get(str(path.relative_to(ROOT))) != shared["sha"](path):
            raise ValueError(f"source differs from full wire proof: {path}")
    paths = (*sources.values(), original, receipt, SHARED, Path(__file__).resolve(), *publisher, *wire_inputs)
    repo_inputs = {str(path.relative_to(ROOT)): path for path in paths}
    inputs = shared["pin"](repo_inputs)
    tool_inputs, rust_std, tools, qemu_version = shared["qualified_tools"](args)
    with tempfile.TemporaryDirectory(prefix="fv-v2-wire-x86-") as tmp:
        work = Path(tmp)
        shared["stage"](work, sources)
        (work / "test_runtime.rs").unlink()
        for name, source in {**wire, **{name: ARTICLE / name for name in runtime[:2]}}.items():
            (work / name).write_bytes(source.read_bytes())
        with (work / "lib.rs").open("a") as library_source:
            for module in MODULES:
                library_source.write(f"pub mod {module};\n")
        generated = {path.name: shared["sha"](path) for path in sorted(work.glob("*.rs"))}
        library = work / "libwire_focus.rlib"
        binary = work / "test_live"
        shared["run_in_namespace"](args, work, [
            (shared["compile_library"](args, work, "wire_focus", library, "--rlimit", "40"), "proof"),
            (shared["compile_binary"](args, work, library, "prompt_wire_gate", work / "test_live.rs", binary), "link"),
            ([sys.executable, "-B", "-c", RUN_PIPE_TESTS, ARTICLE / "test_live.py", binary], "pipe-tests"),
            ([sys.executable, "-B", ARTICLE / "test_decimal_boundaries.py", binary], "decimal-tests"),
        ])
        shared["machine"](binary, 62)
        verified = shared["strict_count"](work)
        tests = (work / "pipe-tests").read_text()
        test_count = re.findall(r"^Ran (\d+) tests in \d+(?:\.\d+)?s$", tests, re.M)
        decimal = (work / "decimal-tests").read_text().strip()
        if verified != 70 or test_count != ["8"] or not tests.rstrip().endswith("\nOK") or decimal != DECIMAL:
            raise ValueError("unexpected strict proof or original pipe test output")
    if shared["pin"](repo_inputs) != inputs:
        raise ValueError("replay source input changed")
    shared["validate_tools"](tool_inputs, rust_std, tools)
    return {
        "format": "fv-zdr/padded-v2-prompt-wire-x86-focus/v1",
        "execution": "qemu-user-x86-64-in-private-binfmt-namespace",
        "executable_machine": "ELF64 x86-64",
        "verified": verified,
        "strict_flags": shared["STRICT"],
        "pipe_tests": int(test_count[0]),
        "decimal_stdout": decimal,
        "verus": shared["VERSION"],
        "rustc": shared["RUST"],
        "qemu": qemu_version,
        "inputs_sha256": inputs,
        "staged_sha256": generated,
        "tools_sha256": tools,
    }


if __name__ == "__main__":
    shared = runpy.run_path(str(SHARED))
    args = shared["argument_parser"](__doc__).parse_args()
    print(json.dumps(replay(args, shared), indent=2, sort_keys=True))
