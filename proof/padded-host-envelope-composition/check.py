"""Replay both outer host envelopes and their signed packet-bound composition."""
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
HOST = PROOF / "padded-common-host-envelope"
SUPPORTED = PROOF / "padded-supported-reply-envelope"
PACKET = PROOF / "padded-sensitive-worker-cost"
ADAPTIVE = PROOF / "response-token-budget"
CONTROLS = (
    ("drop_the_real_exterior_cost", "charge(real_arm) * ideal.total + charge(ideal) * real_arm.total",
     "charge(ideal) * real_arm.total"),
    ("drop_the_ideal_exterior_cost", "charge(real_arm) * ideal.total + charge(ideal) * real_arm.total",
     "charge(real_arm) * ideal.total"),
    ("replace_the_packet_roster_denominator", "(p.precision * p.roster) * (charge(real_arm)",
     "(p.precision * real_arm.total) * (charge(real_arm)"),
)


def check(work):
    rank = runpy.run_path(str(PROOF / "padded-rank-joint-law" / "check.py"))
    driver = rank["load"]("composition_boundary", rank["BOUNDARY_CHECK"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    sha = rank["sha"]
    toolchain = rank["tools_identity"](verus)
    host = json.loads((HOST / "evidence.json").read_bytes())["inputs_sha256"]
    supported = json.loads((SUPPORTED / "evidence.json").read_bytes())["inputs_sha256"]
    packet = json.loads((PACKET / "evidence.json").read_bytes())["inputs_sha256"]
    modules = runpy.run_path(str(HOST / "check.py"))["MODULES"]
    linked = [*(ADAPTIVE / (module + ".rs") for module in modules), HOST / "envelope.rs",
              SUPPORTED / "supported.rs"]
    pins = {
        str(path.relative_to(ROOT)): sha(path)
        for path in (HERE / "check.py", HERE / "composition.rs", HOST / "evidence.json",
                     SUPPORTED / "evidence.json", PACKET / "evidence.json")
    }
    for paths in (host, supported, packet):
        for path, digest in paths.items():
            if sha(ROOT / path) != digest:
                raise ValueError(f"predecessor input changed: {path}")
    for path in [*linked, PACKET / "sensitive.rs", PROOF / "packet-traffic-privacy" / "traffic.rs"]:
        pins[str(path.relative_to(ROOT))] = sha(path)
    for path in (*linked, HERE / "composition.rs"):
        shutil.copyfile(path, work / path.name)
    lib = work / "lib.rs"
    lib.write_text("".join(f"pub mod {module};\n" for module in (*modules, "envelope", "supported", "composition")))
    flags = [verus, "--edition=2021", "--crate-type", "lib", "--num-threads", "1", "--rlimit", "40",
             "--triggers-mode", "silent"]
    mode = ["--no-cheating", "--compile"]
    verified = driver.strict([*flags, *mode, lib], work)
    source = work / "composition.rs"
    original = source.read_text()
    rejected = []
    for label, before, after in CONTROLS:
        if original.count(before) != 1:
            raise ValueError(f"changed mutation anchor: {label}")
        source.write_text(original.replace(before, after))
        try:
            args = [*flags, "--verify-only-module", "composition", "--verify-function", "different_masses", lib]
            code, log = driver.run(args, work)
        finally:
            source.write_text(original)
        failure = re.search(r"^error: (assertion failed|expression simplifies to [^\n]+which evaluates to false)",
                            log, re.M)
        if code != 1 or not failure or re.search(r"resource limit|timed out|internal error|^error\[E", log, re.M | re.I):
            raise ValueError(f"{label}: {log[-6000:]}")
        rejected.append({"mutation": label, "error": failure[1]})
    for paths in (pins, host, supported, packet):
        for path, digest in paths.items():
            if sha(ROOT / path) != digest:
                raise ValueError(f"changed dependency during replay: {path}")
    return {"verified": verified, "rejected": rejected, "toolchain": toolchain,
            "inputs_sha256": pins, "strict_flags": mode}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="padded-host-envelope-composition-") as directory:
        print(json.dumps(check(Path(directory)), indent=2, sort_keys=True))
