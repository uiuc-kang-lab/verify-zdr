"""Link the strict ARM controller library to a real Linux pipe fixture."""

import argparse
from hashlib import file_digest
import json
from pathlib import Path
import struct
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ARTICLE = HERE.parent
PROOF = ARTICLE.parent
ROOT = PROOF.parent
PREVIOUS = PROOF / "padded-v2-enrolled-reader/live.rs"
EXPECTED = (
    "stock_accept=send_true stock_refuse=send_false foreign=no_read would_block=preserves_prompt request=one_shot",
    "ready_poll_then_clean_eof=retains_original_stock_decision",
    "malformed=aborts_stock partial_eof=aborts_stock closed_enrollment=no_read_or_dispatch",
    "blocking_anonymous_pipe=refused",
)


def sha(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def descriptor_checks(path):
    source = path.read_bytes()
    flags = source[source.index(b"const F_GETFL:"):source.index(b"\n}", source.index(b"unsafe extern")) + 2]
    return flags, source[source.index(b"fn check_reader("):]


def replay(args):
    formal = ARTICLE / "evidence.json"
    receipt = json.loads(formal.read_bytes())
    if (receipt["strict_flags"] != ["--no-cheating", "--compile"] or receipt["verified_joined_graph"] <= 0
            or receipt["toolchain"]["platform"] != {"arch": "aarch64", "os": "linux"}):
        raise ValueError("expected the strict AArch64 enrolled controller proof")
    verified_source = ARTICLE / "delivery.rs"
    if receipt["inputs_sha256"].get(str(verified_source.relative_to(ROOT))) != sha(verified_source):
        raise ValueError("enrolled controller source changed since verification")
    if sha(args.library) != args.library_sha256:
        raise ValueError("compiled controller library differs from the selected strict build")
    for name, digest in receipt["exports_sha256"].items():
        directory = args.boundary if "confined_boundary" in name else args.roster
        if sha(directory / name) != digest:
            raise ValueError(f"changed original export: {name}")
    for name, digest in receipt["toolchain"]["tools_sha256"].items():
        if sha(args.verus_tools / name) != digest:
            raise ValueError(f"changed qualified tool: {name}")
    rust = subprocess.check_output([args.rustc, "-vV"], text=True)
    if "host: aarch64-unknown-linux-gnu" not in rust.splitlines() or sha(args.rustc) != receipt["toolchain"]["rustc_sha256"]:
        raise ValueError("unexpected Rust compiler for the strict ARM crate")
    if descriptor_checks(HERE / "source.rs") != descriptor_checks(PREVIOUS):
        raise ValueError("descriptor validation differs from the original Linux reader")
    sources = (formal, verified_source, PREVIOUS, HERE / "check.py", HERE / "source.rs", HERE / "test_runtime.rs")
    inputs = {str(path.relative_to(ROOT)): sha(path) for path in sources}
    with tempfile.TemporaryDirectory(prefix="fv-v2-enrolled-controller-linux-") as directory:
        output = Path(directory) / "test_enrolled_controller"
        compile_args = [args.rustc, "--edition=2021", "-C", "opt-level=2"]
        for dependency in (args.boundary, args.roster, args.verus_tools):
            compile_args.extend(["-L", f"dependency={dependency}"])
        for name, path in (("fixture", args.library), ("vstd", args.verus_tools / "libvstd.rlib"),
                           ("confined_boundary", args.boundary / "libconfined_boundary.rlib")):
            compile_args.extend(["--extern", f"{name}={path}"])
        subprocess.run([*compile_args, HERE / "test_runtime.rs", "-o", output], check=True, timeout=120)
        with output.open("rb") as stream:
            header = stream.read(20)
        if header[:7] != b"\x7fELF\x02\x01\x01" or struct.unpack_from("<H", header, 18)[0] != 183:
            raise ValueError("wrong runtime architecture")
        runtime = subprocess.check_output([output], text=True, timeout=20).splitlines()
        if tuple(runtime) != EXPECTED:
            raise ValueError(f"unexpected enrolled controller runtime output: {runtime}")
    for source in sources:
        if sha(source) != inputs[str(source.relative_to(ROOT))]:
            raise ValueError(f"source input changed during replay: {source}")
    if sha(args.library) != args.library_sha256:
        raise ValueError("compiled controller changed during replay")
    return {
        "format": "fv-zdr/padded-v2-enrolled-controller-linux/v1",
        "execution": "native-aarch64-linux-pipe-runtime-fixture",
        "executable_machine": "ELF64 AArch64",
        "compiled_library_sha256": args.library_sha256,
        "formal_verified_obligations": receipt["verified_joined_graph"],
        "formal_strict_flags": receipt["strict_flags"],
        "rustc": rust.splitlines(),
        "runtime_stdout": runtime,
        "inputs_sha256": inputs,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("library", "boundary", "roster", "verus-tools", "rustc"):
        parser.add_argument("--" + name, required=True, type=lambda value: Path(value).resolve(strict=True))
    parser.add_argument("--library-sha256", required=True)
    print(json.dumps(replay(parser.parse_args()), indent=2, sort_keys=True))
