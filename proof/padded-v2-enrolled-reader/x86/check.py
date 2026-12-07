"""Strictly compile the enrolled reader and run real Linux pipe cases under x86-64."""

import json
from pathlib import Path
import runpy
import tempfile


HERE = Path(__file__).resolve().parent
ARTICLE = HERE.parent
PROOF = ARTICLE.parent
ROOT = PROOF.parent
NOTICE = PROOF / "padded-v2-enrolled-notice-count"
WIRE = PROOF / "padded-v2-prompt-wire-gate"
SHARED = PROOF / "padded-v2-streaming-prompt-controller/x86/check.py"
NOTICE_X86 = NOTICE / "x86/evidence.json"
NOTICE_X86_SHA256 = "7cf449d1608f7919a64e6e20ca3d77489c5e94dfaa14cd418a3fed9c6ac26200"
WIRE_MODULES = ("wire", "wire_gate", "wire_identity")
RUNTIME = (
    "split_cases=61 would_block=preserves_prefix foreign=no_read completed_eof=preserves_selection\n"
    "empty_eof=closed truncated_eof=invalid malformed=invalid explicit_stop=closed fresh_refusal=one_shot\n"
    "one_read_bytes=64 kernel_tail=32 blocking_writer_regular=refused\n"
    "max_address_false_reads=51 max_address_false_bytes=114 notices=1 final_poll=invalid\n"
)


def authenticate(receipt, paths, shared):
    pins = receipt["inputs_sha256"]
    for path in paths:
        if pins.get(str(path.relative_to(ROOT))) != shared["sha"](path):
            raise ValueError(f"source differs from its strict predecessor: {path}")


def shape_source(path):
    source = path.read_bytes()
    flags = source[source.index(b"const F_GETFL:"):source.index(b"\n}", source.index(b"unsafe extern")) + 2]
    body = source[source.index(b"fn check_reader("):]
    return flags, body


def replay(args, shared):
    sources, streaming_receipt = shared["streaming_sources"]()
    reader_receipt = ARTICLE / "evidence.json"
    reader_check = ARTICLE / "check.py"
    live = ARTICLE / "live.rs"
    previous_live = WIRE / "live.rs"
    notice_check = NOTICE / "x86/check.py"
    if shared["sha"](NOTICE_X86) != NOTICE_X86_SHA256:
        raise ValueError("changed focused x86 notice receipt")
    prior_x86 = json.loads(NOTICE_X86.read_bytes())
    full_reader = json.loads(reader_receipt.read_bytes())
    if (full_reader["strict_flags"] != shared["STRICT"] or full_reader["verified_joined_graph"] <= 0
            or not full_reader["rejected"]):
        raise ValueError("expected the full strict enrolled reader proof with its controls")
    if shape_source(live) != shape_source(previous_live):
        raise ValueError("enrolled reader differs from the original Linux descriptor checks")

    wire = {f"{module}.rs": WIRE / f"{module}.rs" for module in WIRE_MODULES}
    auth_paths = (*wire.values(), previous_live, NOTICE / "notice.rs", ARTICLE / "read.rs", reader_check)
    authenticate(full_reader, auth_paths, shared)
    authenticate(prior_x86, (*wire.values(), NOTICE / "notice.rs", SHARED, notice_check), shared)
    paths = (*sources.values(), streaming_receipt, NOTICE_X86, SHARED, reader_receipt,
             *auth_paths, notice_check, live, HERE / "check.py", HERE / "test_runtime.rs")
    repo = {str(path.relative_to(ROOT)): path for path in paths}
    inputs = shared["pin"](repo)
    tool_inputs, rust_std, tools, qemu = shared["qualified_tools"](args)
    if tools != prior_x86["tools_sha256"] or qemu != prior_x86["qemu"]:
        raise ValueError("x86 tools differ from the focused enrolled notice receipt")

    with tempfile.TemporaryDirectory(prefix="fv-v2-enrolled-reader-x86-") as directory:
        work = Path(directory)
        shared["stage"](work, sources)
        for name, original in {**wire, "enrolled_reader.rs": ARTICLE / "read.rs", "live.rs": live,
                               "test_runtime.rs": HERE / "test_runtime.rs"}.items():
            (work / name).write_bytes(original.read_bytes())
        (work / "notice_count.rs").write_text(runpy.run_path(str(reader_check))["staged_notice"]())
        with (work / "lib.rs").open("a") as stage:
            for module in (*WIRE_MODULES, "notice_count", "enrolled_reader"):
                stage.write(f"pub mod {module};\n")
        generated = {source.name: shared["sha"](source) for source in sorted(work.glob("*.rs"))}
        for name in ("controller.rs", "gate.rs", "history.rs", "ingress.rs", *wire):
            if generated[name] != prior_x86["staged_sha256"][name]:
                raise ValueError(f"x86 WireGate staged source changed: {name}")
        library = work / "libenrolled_reader.rlib"
        binary = work / "test_reader"
        shared["run_in_namespace"](args, work, [
            (shared["compile_library"](args, work, "enrolled_reader", library, "--rlimit", "40"), "proof"),
            (shared["compile_binary"](args, work, library, "enrolled_reader", work / "test_runtime.rs", binary), "link"),
            ([binary], "runtime"),
        ])
        shared["machine"](binary, 62)
        verified = shared["strict_count"](work)
        runtime = (work / "runtime").read_text()
        if verified <= prior_x86["verified"] or runtime != RUNTIME:
            raise ValueError(f"unexpected strict proof count or pipe harness output:\n{runtime}")

    if shared["pin"](repo) != inputs:
        raise ValueError("replay source input changed")
    shared["validate_tools"](tool_inputs, rust_std, tools)
    return {
        "format": "fv-zdr/padded-v2-enrolled-reader-x86-focus/v1",
        "execution": "qemu-user-x86-64-in-private-binfmt-namespace",
        "executable_machine": "ELF64 x86-64",
        "verified": verified,
        "strict_flags": shared["STRICT"],
        "runtime_stdout": runtime.splitlines(),
        "verus": shared["VERSION"],
        "rustc": shared["RUST"],
        "qemu": qemu,
        "inputs_sha256": inputs,
        "staged_sha256": generated,
        "tools_sha256": tools,
    }


if __name__ == "__main__":
    shared = runpy.run_path(str(SHARED))
    args = shared["argument_parser"](__doc__).parse_args()
    print(json.dumps(replay(args, shared), indent=2, sort_keys=True))
