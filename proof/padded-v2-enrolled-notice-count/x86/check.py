"""Strictly compile and test the enrolled typed notice on x86-64 under QEMU."""

import json
from pathlib import Path
import runpy
import tempfile


HERE = Path(__file__).resolve().parent
ARTICLE = HERE.parent
PROOF = ARTICLE.parent
ROOT = PROOF.parent
WIRE = PROOF / "padded-v2-prompt-wire-gate"
SHARED = PROOF / "padded-v2-streaming-prompt-controller/x86/check.py"
WIRE_X86 = WIRE / "x86/evidence.json"
WIRE_X86_SHA256 = "729df58494677a011c17430310e81c93cefc88dcdf754b49abde235221ef4660"
WIRE_MODULES = ("wire", "wire_gate", "wire_identity")
RUNTIME = (
    "addresses=60 records=120 splits=4800 typed_notices=4800\n"
    "byte_stream=complete_once duplicate=retired\n"
    "malformed=retired foreign=retired same_chunk_junk=no_notice\n"
    "explicit_stop=no_notice empty_eof=retired partial_eof=retired\n"
    "fresh_same_address=independent refusal=typed_and_one_shot\n"
)


def authenticate(receipt, paths, shared):
    pins = receipt["inputs_sha256"]
    for path in paths:
        if pins.get(str(path.relative_to(ROOT))) != shared["sha"](path):
            raise ValueError(f"source differs from its strict predecessor: {path}")


def replay(args, shared):
    sources, streaming_receipt = shared["streaming_sources"]()
    notice_receipt = ARTICLE / "evidence.json"
    if shared["sha"](WIRE_X86) != WIRE_X86_SHA256:
        raise ValueError("changed focused x86 WireGate receipt")
    prior_x86 = json.loads(WIRE_X86.read_bytes())
    full_notice = json.loads(notice_receipt.read_bytes())
    if (full_notice["strict_flags"] != shared["STRICT"] or full_notice["verified_joined_graph"] <= 0
            or len(full_notice["rejected"]) != 3):
        raise ValueError("expected the full strict enrolled notice proof with its controls")

    wire = {f"{module}.rs": WIRE / f"{module}.rs" for module in WIRE_MODULES}
    auth_paths = (*wire.values(), ARTICLE / "notice.rs", ARTICLE / "check.py")
    authenticate(full_notice, auth_paths, shared)
    authenticate(prior_x86, (*wire.values(), SHARED), shared)
    paths = (*sources.values(), streaming_receipt, WIRE_X86, SHARED, notice_receipt,
             *auth_paths, HERE / "check.py", HERE / "test_runtime.rs")
    repo = {str(path.relative_to(ROOT)): path for path in paths}
    inputs = shared["pin"](repo)
    tool_inputs, rust_std, tools, qemu = shared["qualified_tools"](args)
    if tools != prior_x86["tools_sha256"] or qemu != prior_x86["qemu"]:
        raise ValueError("x86 tools differ from the focused WireGate receipt")

    with tempfile.TemporaryDirectory(prefix="fv-v2-enrolled-notice-x86-") as directory:
        work = Path(directory)
        shared["stage"](work, sources)
        (work / "test_runtime.rs").unlink()
        for name, original in {**wire, "notice_count.rs": ARTICLE / "notice.rs",
                               "test_runtime.rs": HERE / "test_runtime.rs"}.items():
            (work / name).write_bytes(original.read_bytes())
        with (work / "lib.rs").open("a") as stage:
            for module in (*WIRE_MODULES, "notice_count"):
                stage.write(f"pub mod {module};\n")
        generated = {source.name: shared["sha"](source) for source in sorted(work.glob("*.rs"))}
        for name in ("controller.rs", "gate.rs", "history.rs", "ingress.rs", *wire):
            if generated[name] != prior_x86["staged_sha256"][name]:
                raise ValueError(f"x86 WireGate staged source changed: {name}")
        library = work / "libnotice_focus.rlib"
        binary = work / "test_notice"
        shared["run_in_namespace"](args, work, [
            (shared["compile_library"](args, work, "notice_focus", library, "--rlimit", "40"), "proof"),
            (shared["compile_binary"](args, work, library, "notice_focus", work / "test_runtime.rs", binary), "link"),
            ([binary], "runtime"),
        ])
        shared["machine"](binary, 62)
        verified = shared["strict_count"](work)
        runtime = (work / "runtime").read_text()
        if verified <= prior_x86["verified"] or runtime != RUNTIME:
            raise ValueError("unexpected strict proof count or notice harness output")

    if shared["pin"](repo) != inputs:
        raise ValueError("replay source input changed")
    shared["validate_tools"](tool_inputs, rust_std, tools)
    return {
        "format": "fv-zdr/padded-v2-enrolled-notice-x86-focus/v1",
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
