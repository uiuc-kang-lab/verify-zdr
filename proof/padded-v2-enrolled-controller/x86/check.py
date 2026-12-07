"""Strict native x86 build and runtime checks for the selected serial response controller."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess

HERE = Path(__file__).resolve().parent
ARTICLE = HERE.parent
PROOF = ARTICLE.parent
ROOT = PROOF.parent
STRICT = ["--no-cheating", "--compile"]
CHECK = ARTICLE / "check.py"
BASE = ARTICLE / "evidence.json"
BASE_SHA256 = "c1b92076b3b6469147f58780fb96f2275f2ddb5411c76c47b4bb7cc906fcf0dc"
PIPE_BASE = ARTICLE / "linux/evidence.json"
PIPE_BASE_SHA256 = "f41b15b647fa87a7a5f38b6febe3668895d54f26a1673c0c9a7426ffc446aee8"
IMPORTS = PROOF / "padded-raw-application/check.py"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage(work, parent, native, pins):
    with native.checkout_reads() as reads:
        lib, sources = runpy.run_path(str(parent["REQUEST"]))["stage"](work, native)
    modules = parent["MODULES"]
    for path in {*reads, *sources, *modules.values(), parent["REQUEST"], CHECK}:
        if path.is_file() and pins.get(str(path.relative_to(ROOT))) != sha(path):
            raise ValueError(f"unqualified controller source {path}")
    route = runpy.run_path(str(PROOF / "padded-v2-serial-route/check.py"))
    reader = runpy.run_path(str(PROOF / "padded-v2-enrolled-reader/check.py"))
    for module, path in modules.items():
        code = path.read_text()
        if module == "serial_work":
            for name in ("raw_reconcile", "notice_raw", "selection_raw"):
                marker = f"\nproof fn {name}("
                if code.count(marker) != 1:
                    raise ValueError(f"changed original proof function {name}")
                code = code.replace(marker, f"\npub proof fn {name}(")
        elif module == "notice_count":
            code = reader["staged_notice"]()
        elif module == "serial_controller":
            code = route["seat_accessor"](code)
        elif module == "reserved_serial_controller":
            code = route["ready_router"](code)
            anchor = "ensures retained==(!old(self).seen() && n.session==0),"
            if code.count(anchor) != 1:
                raise ValueError("changed original notice contract")
            code = code.replace(anchor, anchor + """
            final(self).own_cache()==old(self).own_cache(),
            retained ==> final(self).slots()[0]==gate::Gate::Ready(n.accepted),""")
        lib.with_name(module + ".rs").write_text(code)
    with lib.open("a") as crate:
        for module in modules:
            crate.write(f"pub mod {module};\n")
    shutil.copyfile(HERE / "cut.rs", lib.with_name("x86_cut.rs"))
    with lib.open("a") as crate:
        crate.write("pub mod x86_cut;\n")
    return lib


def run(directory):
    parent = runpy.run_path(str(CHECK))
    rank = runpy.run_path(str(parent["RANK"]))
    native = rank["load"]("x86_roster", rank["ROSTER_BUILD"])
    driver = rank["load"]("x86_verifier", rank["BOUNDARY_CHECK"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    if identity["platform"] != {"os": "linux", "arch": "x86_64"}:
        raise ValueError("expected the qualified native x86-64 Linux toolchain")
    if sha(BASE) != BASE_SHA256:
        raise ValueError("changed enrolled controller proof receipt")
    directory.mkdir()
    _, _, _, _, boundary, roster, rebuilt_identity, boundary_count, closure = runpy.run_path(
        str(IMPORTS))["imports"](directory)
    if rebuilt_identity != identity:
        raise ValueError("native imports and controller used different verifier toolchains")
    exports = closure["exports_sha256"].copy()
    for name in ("confined_boundary.vir", "libconfined_boundary.rlib"):
        exports[name] = sha(boundary / name)
    work = directory / "controller"
    work.mkdir()
    base = json.loads(BASE.read_bytes())
    pins = base["inputs_sha256"].copy()
    if sha(PIPE_BASE) != PIPE_BASE_SHA256:
        raise ValueError("changed original Linux runtime receipt")
    for name, digest in json.loads(PIPE_BASE.read_bytes())["inputs_sha256"].items():
        if pins.setdefault(name, digest) != digest:
            raise ValueError(f"conflicting original Linux runtime dependency {name}")
    for path, pin in pins.items():
        if sha(ROOT / path) != pin:
            raise ValueError(f"changed original proof input {path}")
    lib = stage(work, parent, native, pins)
    library = work / "libcontroller.rlib"
    flags = rank["flags"](verus, boundary, roster)
    control = runpy.run_path(str(parent["REJECT"]))["require_rejection"]
    target = lib.with_name("x86_cut.rs")
    rejected = control(driver, [*flags, "--verify-only-module", "x86_cut", "--verify-function",
                                "source_choice", lib], work, target, "ignore_missing_preparation", "source_choice",
                       "registered && enabled == response::prepared(source,state,0,frame)", "registered && enabled")
    checked = driver.strict([*flags, *STRICT, "-o", library, lib], work)
    if checked != base["verified_joined_graph"] + 1:
        raise ValueError(f"different number of verified controller obligations: {checked}")
    rustc = Path(subprocess.check_output(["rustup", "which", "rustc"], text=True).strip())
    if sha(rustc) != identity["rustc_sha256"]:
        raise ValueError("different runtime compiler")
    tools = Path(os.environ.get("ZDR_VERUS_TOOLS", verus.parent))
    original = ARTICLE / "linux"
    harness = work / "runtime.rs"
    # Preserve every existing pipe case. Add the response cases in the same fixture module.
    body = (original / "test_runtime.rs").read_text()
    anchor = "fn main() {\n    ready_stock();"
    if body.count(anchor) != 1:
        raise ValueError("changed native fixture entry point")
    harness.write_text(body.replace(anchor, "fn main() {\n    response_cases();\n    ready_stock();")
                       + (HERE / "response.rs").read_text())
    shutil.copyfile(original / "source.rs", work / "source.rs")
    output = work / "pipe-controller"
    args = [rustc, "--edition=2021", "-C", "opt-level=2"]
    for directory in (boundary, roster, tools):
        args.extend(["-L", f"dependency={directory}"])
    for name, path in (("fixture",library), ("vstd",tools/"libvstd.rlib"),
                       ("confined_boundary",boundary/"libconfined_boundary.rlib")):
        args.extend(["--extern", f"{name}={path}"])
    subprocess.run([*args, harness, "-o", output], check=True)
    with output.open("rb") as binary:
        header = binary.read(20)
    if header[:7] != b"\x7fELF\x02\x01\x01" or struct.unpack_from("<H", header, 18)[0] != 62:
        raise ValueError("expected a native x86-64 runtime")
    observed = subprocess.check_output([output], text=True, timeout=20).splitlines()
    baseline = runpy.run_path(str(original/"check.py"))["EXPECTED"]
    if tuple(observed) != ("response_before_request=public threshold_and_one_shot=checked", *baseline):
        raise ValueError(f"unexpected native runtime result: {observed}")
    for name, digest in closure["inputs_sha256"].items():
        if pins.setdefault(name, digest) != digest:
            raise ValueError(f"conflicting native import dependency {name}")
    for path in (BASE, PIPE_BASE, IMPORTS, PROOF / "padded-packet-submission/evidence.json", parent["RANK"], rank["ROSTER_BUILD"], rank["BOUNDARY_CHECK"],
                 *(ROOT / "tee/boundary/src").rglob("*.rs"), HERE/"cut.rs", HERE/"response.rs", HERE/"check.py",
                 original/"test_runtime.rs", original/"source.rs", original/"check.py"):
        pins[str(path.relative_to(ROOT))] = sha(path)
    for name, digest in pins.items():
        if sha(ROOT / name) != digest:
            raise ValueError(f"proof input changed during replay: {name}")
    return {"toolchain":identity, "exports_sha256":exports, "inputs_sha256":pins,
            "verified_imports":{"boundary":boundary_count, **closure["verified"]},
            "staged_roster_sha256":closure["staged_rust_sha256"],
            "verified_joined_graph":checked, "strict_flags":STRICT, "rejected_control":rejected, "runtime_stdout":observed,
            "runtime_sha256":sha(output), "compiled_library_sha256":sha(library)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="new native verification and build directory")
    args = parser.parse_args()
    print(json.dumps(run(args.directory.resolve()), indent=2, sort_keys=True))
