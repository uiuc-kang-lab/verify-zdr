"""Strict replay of the V2 conditional bound with branch-specific retained mass."""
import json
import os
from pathlib import Path
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
PARENT = PROOF / "padded-supported-reply-envelope"
PINS = PARENT / "evidence.json"
COMPOSITION = PROOF / "padded-host-envelope-composition/composition.rs"
SOURCE = HERE / "branch.rs"



def check(work):
    rank = runpy.run_path(str(PROOF / "padded-rank-joint-law/check.py"))
    driver = rank["load"]("supported_reply_driver", rank["BOUNDARY_CHECK"])
    reject = runpy.run_path(str(PROOF / "padded-prompt-acceptance/check.py"))["require_rejection"]
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    toolkit = rank["tools_identity"](verus)
    sha = rank["sha"]
    pins = json.loads(PINS.read_bytes())["inputs_sha256"]
    pins[str(PINS.relative_to(ROOT))] = sha(PINS)
    for path in (Path(__file__).resolve(), SOURCE, COMPOSITION):
        pins[str(path.relative_to(ROOT))] = sha(path)

    def validate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed input: {name}")

    validate()
    lib = work / "lib.rs"
    with lib.open("w") as root:
        for name in sorted(pins):
            path = ROOT / name
            if path.suffix == ".rs":
                shutil.copyfile(path, work / path.name)
                name = "host_composition" if path == COMPOSITION else path.stem
                root.write(f'#[path="{path.name}"] pub mod {name};\n')
    args = [verus, "--edition=2021", "--crate-type", "lib", "--num-threads", "1",
            "--rlimit", "40", "--triggers-mode", "silent"]
    mode = ["--no-cheating", "--compile"]
    count = driver.strict([*args, *mode, lib], work)
    target = "bounded_charge"
    focus = [*args, "--verify-only-module", "branch", "--verify-function", target, lib]
    control = reject(driver, focus, work, work / SOURCE.name, "credit_an_uncovered_reply",
                     target, "    } else { 0 }", "    } else { 1 }")
    validate()
    return {"verified": count, "rejected": [control], "strict_flags": mode,
            "toolchain": toolkit, "inputs_sha256": pins}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="branch-reply-envelope-") as directory:
        print(json.dumps(check(Path(directory)), indent=2, sort_keys=True))
