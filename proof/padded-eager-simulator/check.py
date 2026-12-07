"""Rebuild the comparison with the original network port and a public exact-fill receipt plan."""
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
NATIVE = PROOF / "padded-cutoff-schedule/native.py"
BOUNDARY = PROOF / "padded-vm2-interruption-proof/check.py"
JOINT = PROOF / "padded-joint-schedule"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def section(source, start, stop):
    if source.count(start) != 1:
        raise ValueError(f"ambiguous source section at {start}")
    left = source.index(start)
    return source[left:source.index(stop, left)]


def replace_once(source, before, after):
    if source.count(before) != 1:
        raise ValueError(f"source anchor changed: {before}")
    return source.replace(before, after)


def stage(work, native):
    lib, paths = native["schedule_stage"](work)
    network = (JOINT / "network_ideal.rs").read_text()
    original = section(network, "pub open spec fn propose", "pub open spec fn related")
    revised = replace_once(original, "i::plan::<D>(idx,m.0,cmd)", "plan::<D>(idx,m.0,cmd)")
    article = replace_once((HERE / "eager.rs").read_text(), "// ORIGINAL_IDEAL_WORLD", revised)
    lib.with_name("eager.rs").write_text(article)

    bound = (JOINT / "bound.rs").read_text()
    helpers = [section(bound, start, stop) for start, stop in (
        ("pub struct Setup", "pub open spec fn witness"),
        ("proof fn symmetric", "pub proof fn cause"),
        ("proof fn triangle", "proof fn side"),
    )]
    source = replace_once((HERE / "advantage.rs").read_text(), "// ORIGINAL_BOUND_HELPERS", "\n".join(helpers))
    lib.with_name("advantage.rs").write_text(source)
    driver = PROOF / "padded-simulator-reader/driver.rs"
    shutil.copyfile(driver, lib.with_name("driver.rs"))
    shutil.copyfile(JOINT / "population.rs", lib.with_name("population.rs"))
    with lib.open("a") as output:
        output.write("pub mod driver;\npub mod population;\npub mod eager;\npub mod advantage;\n")
    return lib, [*paths, driver, JOINT / "bound.rs", JOINT / "population.rs",
                 HERE / "eager.rs", HERE / "advantage.rs", HERE / "check.py", NATIVE, BOUNDARY]


def verify(work, lib, flags, *options):
    return subprocess.run([*flags, *options, lib], cwd=work, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=1200)


def check(work):
    native = runpy.run_path(str(NATIVE))
    previous = runpy.run_path(str(BOUNDARY))
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    tools = Path(os.environ.get("ZDR_VERUS_TOOLS", verus.parent))
    binaries = {}
    for name in previous["TOOL_FILES"]:
        path = tools / name
        if not path.is_file():
            path, = tools.glob(name + ".*")
        binaries[path.name] = sha(path)
    compiler = Path(subprocess.check_output(["rustup", "which", "rustc"], text=True).strip())
    boundary, boundary_count = previous["boundary"](work, verus)
    roster, dependencies = native["exports"](work, boundary, verus)
    with native["checkout_reads"]() as reads:
        lib, paths = stage(work, native)
    paths.extend(path for path in reads if path.is_file())
    pins = {**dependencies["inputs_sha256"],
            **{str(path.relative_to(ROOT)): sha(path) for path in paths},
            **{str(p.relative_to(ROOT)): sha(p) for p in (ROOT / "tee/boundary/src").rglob("*.rs")}}
    flags = [verus, "--crate-type", "lib", "--num-threads", "2", "--rlimit", "40",
             "--triggers-mode", "silent", *native["import_flags"](roster, boundary)]
    result = verify(work, lib, flags, "--no-cheating", "--compile")
    count = re.search(r"^verification results:: ([1-9]\d*) verified, 0 errors$", result.stdout, re.M)
    if result.returncode or not count:
        raise ValueError(result.stdout[-8000:])
    controls = [
        ("reject_completed_native_read", "eager", "receipt_ready", "sockets[address].offset!=61474", "sockets[address].offset==61474"),
        ("wait_for_end_probe", "eager", "transition", "if ready(m,addr.socket as nat)", "if false"),
        ("advance_observer_cursor_on_receive", "eager", "transition", "cursors:m.cursors,..p.next", "cursors:input.cursors,..p.next"),
        ("discard_read_disagreement", "eager", "histories", "(act is Read && p!=q) || ", ""),
    ]
    rejected = []
    for label, module, function, old, new in controls:
        path = lib.with_name(f"{module}.rs")
        original = path.read_text()
        try:
            path.write_text(replace_once(original, old, new))
            bad = verify(work, lib, flags, "--verify-only-module", module, "--verify-function", function)
        finally:
            path.write_text(original)
        error = re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)", bad.stdout, re.M)
        if (bad.returncode != 1 or not error or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", bad.stdout)
                or re.search(r"error\[E|resource limit|timed out|internal error", bad.stdout, re.I)):
            raise ValueError(f"{label}: {bad.stdout[-4500:]}")
        rejected.append({"mutation": label, "target": f"{module}::{function}", "error": error[1]})
    if any(sha(ROOT / name) != pin for name, pin in pins.items()):
        raise ValueError("source changed during verification")
    return {"strict_boundary": boundary_count, "strict_roster": dependencies["verified"],
            "strict_application": int(count[1]), "rejected": rejected, "inputs_sha256": pins,
            "tools_sha256": binaries, "rustc_sha256": sha(compiler),
            "verus": subprocess.check_output([verus, "--version"], text=True).strip().splitlines()}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(tmp)), indent=2, sort_keys=True))
