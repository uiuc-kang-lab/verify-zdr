"""Replay the trusted prompt notice and its addressed application refinement."""
import argparse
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
NATIVE = PROOF / "padded-x86-nitro"
COMMON = PROOF / "padded-raw-common-simulator" / "check.py"
GATE_CONTROLS = (
    ("leak_an_accepted_bit_on_rejection", "publish",
     "Completion::Rejected(_) => false,", "Completion::Rejected(_) => true,"),
    ("overwrite_a_prior_notice", "advance",
     "if let Gate::Processing = slots[notice.session] {", "if true {"),
    ("send_on_the_wrong_session", "advance",
     "return Decision::Request(session, bit);", "return Decision::Request(0, bit);"),
)
APPLICATION_CONTROL = (
    "reverse_the_notice_in_the_request_plan", "same_request_move",
    "emission::request(address as nat), accepted)", "emission::request(address as nat), !accepted)",
)


def require_rejection(driver, args, work, source, label, target, old, new):
    original = source.read_text()
    if original.count(old) != 1:
        raise ValueError(f"changed mutation anchor: {label}")
    source.write_text(original.replace(old, new))
    try:
        code, output = driver.run(args, work)
    finally:
        source.write_text(original)
    error = re.search(r"^error: (assertion failed|precondition not satisfied|postcondition not satisfied)", output, re.M)
    if code != 1 or not error or re.search(r"resource limit|timed out|internal error|^error\[E", output, re.I | re.M):
        raise ValueError(f"{label}: {output[-6000:]}")
    return {"mutation": label, "target": target, "error": error[1]}


def stage(work, native):
    lib, paths = runpy.run_path(str(COMMON))["stage"](work, vars(native))
    modules = {"prompt_gate": HERE / "gate.rs", "prompt_application": HERE / "application.rs"}
    with lib.open("a") as out:
        for name, source in modules.items():
            shutil.copyfile(source, lib.with_name(name + ".rs"))
            out.write(f"pub mod {name};\n")
    return lib, [*paths, COMMON, *modules.values()]


def check(work, prepared=None, gate_only=False):
    if prepared is None:
        rank = runpy.run_path(str(PROOF / "padded-rank-joint-law" / "check.py"))
        driver = rank["load"]("prompt_boundary", rank["BOUNDARY_CHECK"])
        native = rank["load"]("prompt_roster", rank["ROSTER_BUILD"])
        verus = Path(os.environ["ZDR_VERUS"]).resolve()
        identity = rank["tools_identity"](verus)
    else:
        rank, driver, native, verus, boundary, roster, identity, n, closure = prepared
    sha = rank["sha"]
    evidence = NATIVE / "native-client-admission.json"
    checker = NATIVE / "native_client_admission.py"
    pins = {
        str(path.relative_to(ROOT)): sha(path)
        for path in (HERE / "check.py", HERE / "gate.rs", evidence, checker)
    }

    def pin(name, digest):
        if pins.setdefault(name, digest) != digest:
            raise ValueError(f"conflicting dependency pin: {name}")

    native_admission = json.loads(evidence.read_bytes())
    pin(str(checker.relative_to(ROOT)), native_admission["checker_sha256"])

    gate_work = work / "gate"
    gate_work.mkdir()
    gate = gate_work / "gate.rs"
    shutil.copyfile(HERE / "gate.rs", gate)
    flags = [verus, "--edition=2021", "--crate-type", "lib", "--num-threads", "1", "--rlimit", "30",
             "--triggers-mode", "silent"]
    counts = {"gate": driver.strict([*flags, "--no-cheating", "--compile", gate], gate_work)}
    controls = [
        require_rejection(driver, [*flags, "--verify-root", "--verify-function", function, gate],
                          gate_work, gate, label, function, old, new)
        for label, function, old, new in GATE_CONTROLS
    ]

    if not gate_only:
        if prepared is None:
            boundary, n = driver.boundary(work, verus)
            roster, closure = native.exports(work, boundary, verus)
        counts.update(boundary=n, **closure["verified"])
        article = work / "article"
        article.mkdir()
        with native.checkout_reads() as reads:
            lib, paths = stage(article, native)
        for receipt in (PROOF / "padded-raw-ordinary" / "evidence.json",
                        PROOF / "padded-dynamic-emission" / "evidence.json"):
            for name, digest in json.loads(receipt.read_bytes())["inputs_sha256"].items():
                pin(name, digest)
            pin(str(receipt.relative_to(ROOT)), sha(receipt))
        for name, digest in closure["inputs_sha256"].items():
            pin(name, digest)
        for path in [*paths, *reads]:
            if path.is_file():
                pin(str(path.relative_to(ROOT)), sha(path))
        flags = rank["flags"](verus, boundary, roster)
        counts["application_and_imports"] = driver.strict([*flags, "--no-cheating", "--compile", lib], article)
        label, function, old, new = APPLICATION_CONTROL
        controls.append(require_rejection(
            driver, [*flags, "--verify-only-module", "prompt_application", "--verify-function", function, lib],
            article, lib.with_name("prompt_application.rs"), label, function, old, new,
        ))

    for name, expected in pins.items():
        if sha(ROOT / name) != expected:
            raise ValueError(f"changed dependency: {name}")
    return {
        "verified": counts,
        "toolchain": identity,
        "inputs_sha256": pins,
        "native_admission_client_sha256": native_admission["client_sha256"],
        "strict_flags": ["--no-cheating", "--compile"],
        "rejected": controls,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--gate-only", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-prompt-acceptance-") as tmp:
        print(json.dumps(check(Path(tmp), gate_only=args.gate_only), indent=2, sort_keys=True))
