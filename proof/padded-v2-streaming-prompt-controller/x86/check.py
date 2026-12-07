"""Strictly compile and run the focused streaming gate as x86-64 under QEMU."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import struct
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ARTICLE = HERE.parent
PROOF = ARTICLE.parent
ROOT = PROOF.parent
VERSION = "0.2026.11.22.1ce6a59"
RUST = "1.100.0"
RUST_COMMIT = "0ef1bc386059596dada8fb65b50425aab2ea637a"
STRICT = ["--no-cheating", "--compile"]
EXPECTED = (
    "streams=66430 rows=323847 prefixes=390277 preview_calls=1561108 "
    "wait=312707 accepted=5570 refused=5570\n"
    "enrollment_streams=39216 rows=189546 no_request=182466 "
    "accepted=3540 refused=3540 interleaved_pair=ok\n"
)


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def pin(paths):
    return {name: sha(path) for name, path in paths.items()}


def tree_digest(directory):
    pinned = {str(path.relative_to(directory)): sha(path)
              for path in sorted(directory.rglob("*")) if path.is_file()}
    return hashlib.sha256(json.dumps(pinned, sort_keys=True).encode("ascii")).hexdigest()


def stage(work, sources):
    controller = sources["controller.rs"].read_text()
    runtime = controller[controller.index("verus! {"):controller.index("// Installation is fixed")]
    (work / "controller.rs").write_text(
        "use crate::{prompt_history as history, prompt_gate as gate};\n"
        "use vstd::prelude::*;\n\n" + runtime + "}\n"
    )
    for name in ("gate.rs", "history.rs", "ingress.rs", "test_runtime.rs"):
        (work / name).write_bytes(sources[name].read_bytes())
    (work / "lib.rs").write_text(
        '#[path = "gate.rs"] pub mod prompt_gate;\n'
        "pub use self::prompt_gate as gate;\n"
        '#[path = "history.rs"] pub mod prompt_history;\n'
        "pub mod controller;\n"
        '#[path = "ingress.rs"] pub mod streaming_ingress;\n'
    )


def machine(path, expected):
    with path.open("rb") as stream:
        header = stream.read(20)
    if header[:7] != b"\x7fELF\x02\x01\x01" or struct.unpack_from("<H", header, 18)[0] != expected:
        raise ValueError(f"wrong ELF machine: {path}")


def registration(qemu):
    if not re.fullmatch(r"[a-zA-Z0-9_./+-]+", str(qemu)):
        raise ValueError("use an absolute QEMU path without shell or binfmt delimiters")

    def escaped(data):
        return "".join(f"\\x{byte:02x}" for byte in data)

    ident = b"\x7fELF\x02\x01\x01" + bytes(9)
    mask = b"\xff" * 7 + bytes(9) + b"\xfe\xff\xff\xff"
    magic = ident + b"\x02\x00\x3e\x00"
    return f":fv-v2-x86:M::{escaped(magic)}:{escaped(mask)}:{qemu}:"


def streaming_sources():
    sources = {
        "controller.rs": ARTICLE / "controller.rs",
        "ingress.rs": ARTICLE / "ingress.rs",
        "gate.rs": PROOF / "padded-prompt-acceptance/gate.rs",
        "history.rs": PROOF / "padded-causal-prompt-history/history.rs",
        "test_runtime.rs": ARTICLE / "test_runtime.rs",
    }
    receipt = ARTICLE / "evidence.json"
    original = json.loads(receipt.read_bytes())
    for path in (sources[key] for key in ("controller.rs", "ingress.rs", "gate.rs", "history.rs")):
        if original["inputs_sha256"].get(str(path.relative_to(ROOT))) != sha(path):
            raise ValueError(f"source differs from full streaming proof: {path}")
    return sources, receipt


def qualified_tools(args):
    vd, rust, libc = args.verus_dir, args.rust_sysroot, args.linux_sysroot
    libs = libc / "usr/lib/x86_64-linux-gnu"
    gcc = libc / "usr/lib/gcc/x86_64-linux-gnu/14"
    rustc = rust / "bin/rustc"
    verus = vd / "verus"
    tool_inputs = {
        **{f"verus/{name}": vd / name for name in (
            "verus", "rust_verify", "z3", "version.json", "libvstd.rlib", "vstd.vir",
            "libverus_builtin.rlib", "libverus_builtin_macros.so", "libverus_state_machines_macros.so",
        )},
        "rust/rustc": rustc,
        **{f"rust/{path.name}": path for path in (rust / "lib").glob("*.so*")},
        "qemu": args.qemu,
        "lld": args.lld,
        **{f"sysroot/{name}": libs / name for name in (
            "ld-linux-x86-64.so.2", "libc.so.6", "libm.so.6", "libgcc_s.so.1", "libstdc++.so.6",
            "libz.so.1", "libc.so", "Scrt1.o", "crti.o", "crtn.o",
        )},
        **{f"sysroot/{name}": gcc / name for name in ("crtbeginS.o", "crtendS.o")},
    }
    rust_std = rust / "lib/rustlib/x86_64-unknown-linux-gnu/lib"
    if not rust_std.is_dir():
        raise ValueError("missing x86-64 Rust standard library")
    tools = pin(tool_inputs)
    std_sha = tree_digest(rust_std)
    for path in (rustc, verus, vd / "rust_verify", vd / "z3"):
        machine(path, 62)
    machine(args.qemu, 183)
    machine(args.lld, 183)
    version = json.loads((vd / "version.json").read_bytes())["verus"]
    if (version["version"], version["commit"], version["platform"]) != (
        VERSION, "1ce6a59bd72713cf486a7660097fe5ac57519617", {"os": "linux", "arch": "x86_64"},
    ):
        raise ValueError("unexpected x86 Verus release")
    qemu_version = subprocess.check_output([args.qemu, "--version"], text=True).splitlines()[0]
    return tool_inputs, rust_std, {**tools, "rust/standard_library_tree": std_sha}, qemu_version


def validate_tools(tool_inputs, rust_std, tools):
    if {**pin(tool_inputs), "rust/standard_library_tree": tree_digest(rust_std)} != tools:
        raise ValueError("replay tool input changed")


def prepare_linker(args, work):
    libc = args.linux_sysroot
    libs = libc / "usr/lib/x86_64-linux-gnu"
    gcc = libc / "usr/lib/gcc/x86_64-linux-gnu/14"
    linker = work / "linker"
    linker.write_text("#!/bin/sh\nexec " + shlex.join([
        str(args.lld), "-flavor", "gnu", f"--sysroot={libc}",
        "--dynamic-linker=/lib64/ld-linux-x86-64.so.2",
        "-L", str(libs), "-L", str(gcc), str(libs / "Scrt1.o"),
        str(libs / "crti.o"), str(gcc / "crtbeginS.o"),
    ]) + ' "$@" ' + shlex.join([str(gcc / "crtendS.o"), str(libs / "crtn.o")]) + "\n")
    linker.chmod(0o700)
    return linker


def run_in_namespace(args, work, steps):
    vd, rust, libc = args.verus_dir, args.rust_sysroot, args.linux_sysroot
    libs = libc / "usr/lib/x86_64-linux-gnu"
    mount = work / "binfmt"
    mount.mkdir()
    steps = [
        ([vd / "verus", "--version"], "verus.version"),
        ([rust / "bin/rustc", "-vV"], "rust.version"),
        *steps,
    ]
    shell = 'set -eu\nulimit -c 0\nmount -t binfmt_misc none "$1"\nprintf %s "$2" > "$1/register"\n'
    for command, output in steps:
        shell += shlex.join(map(str, command)) + " > " + shlex.quote(output) + " 2>&1\n"
    env = dict(os.environ, QEMU_GUEST_BASE="0x800000000000", QEMU_LD_PREFIX=str(libc),
               LD_LIBRARY_PATH=f"{rust / 'lib'}:{libs}", VERUS_Z3_PATH=str(vd / "z3"),
               VERUS_USE_RUSTUP="0")
    run = subprocess.run(
        ["unshare", "--user", "--map-root-user", "--mount", "--propagation", "private",
         "sh", "-c", shell, "x86-replay", mount, registration(args.qemu)],
        cwd=work, env=env, timeout=300,
    )
    if run.returncode:
        logs = "\n".join((work / label).read_text(errors="replace")
                         for _, label in steps if (work / label).exists())
        raise ValueError(f"x86 replay failed with status {run.returncode}:\n{logs[-12000:]}")
    if "Platform: linux_x86_64" not in (work / "verus.version").read_text():
        raise ValueError("wrong executed Verus platform")
    rust_version = (work / "rust.version").read_text()
    expected_rust = {f"commit-hash: {RUST_COMMIT}", f"release: {RUST}", "host: x86_64-unknown-linux-gnu"}
    if not expected_rust.issubset(rust_version.splitlines()):
        raise ValueError("wrong executed compiler identity")


def strict_count(work):
    result = re.findall(r"^verification results:: (\d+) verified, 0 errors$",
                        (work / "proof").read_text(), re.M)
    if len(result) != 1 or int(result[0]) <= 0:
        raise ValueError("unexpected strict verification output")
    return int(result[0])


def compile_library(args, work, crate_name, library, *flags):
    return [args.verus_dir / "verus", "--sysroot", args.rust_sysroot, "--edition=2021",
            "--crate-type", "lib", "--crate-name", crate_name, *STRICT, "--num-threads", "1",
            "--triggers-mode", "silent", *flags, "-o", library, work / "lib.rs"]


def compile_binary(args, work, library, module, source, binary):
    return [args.rust_sysroot / "bin/rustc", "--sysroot", args.rust_sysroot, "--edition=2021",
            "-C", "opt-level=2", "-C", f"linker={prepare_linker(args, work)}",
            "-C", "linker-flavor=ld", "-L", f"dependency={args.verus_dir}",
            "--extern", f"{module}={library}", source, "-o", binary]


def replay(args):
    sources, receipt = streaming_sources()
    repo_inputs = {str(path.relative_to(ROOT)): path for path in (*sources.values(), receipt, Path(__file__).resolve())}
    inputs = pin(repo_inputs)
    tool_inputs, rust_std, tools, qemu_version = qualified_tools(args)
    with tempfile.TemporaryDirectory(prefix="fv-v2-stream-x86-") as tmp:
        work = Path(tmp)
        stage(work, sources)
        generated = {p.name: sha(p) for p in sorted(work.glob("*.rs"))}
        library = work / "libstreaming_focus.rlib"
        binary = work / "test_stream"
        run_in_namespace(args, work, [
            (compile_library(args, work, "streaming_focus", library), "proof"),
            (compile_binary(args, work, library, "application", work / "test_runtime.rs", binary), "link"),
            ([binary], "runtime"),
        ])
        machine(binary, 62)
        verified = strict_count(work)
        runtime = (work / "runtime").read_text()
        if verified != 37 or runtime != EXPECTED:
            raise ValueError("unexpected Verus or exhaustive harness output")
    if pin(repo_inputs) != inputs:
        raise ValueError("replay source input changed")
    validate_tools(tool_inputs, rust_std, tools)
    return {
        "format": "fv-zdr/padded-v2-streaming-prompt-x86-focus/v1",
        "execution": "qemu-user-x86-64-in-private-binfmt-namespace",
        "executable_machine": "ELF64 x86-64",
        "verified": verified,
        "strict_flags": STRICT,
        "runtime_stdout": runtime.splitlines(),
        "verus": VERSION,
        "rustc": RUST,
        "qemu": qemu_version,
        "inputs_sha256": inputs,
        "staged_sha256": generated,
        "tools_sha256": tools,
    }


def argument_parser(description):
    parser = argparse.ArgumentParser(description=description)
    for name in ("verus-dir", "rust-sysroot", "linux-sysroot", "qemu", "lld"):
        parser.add_argument("--" + name, required=True, type=lambda value: Path(value).resolve(strict=True))
    return parser


if __name__ == "__main__":
    print(json.dumps(replay(argument_parser(__doc__).parse_args()), indent=2, sort_keys=True))
