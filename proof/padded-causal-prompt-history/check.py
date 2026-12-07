"""Strictly verify the addressed prompt transcript against its original gate."""
import json
import os
from pathlib import Path
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
PARENT = PROOF / "padded-prompt-acceptance"
CONTROLS = (
    ("infer_a_bit_before_completion", "next_is_causal",
     "gate::replay(Seq::new(count, |_| gate::Gate::Processing), stimuli(prior)).0",
     "gate::replay(Seq::new(count, |_| gate::Gate::Ready(false)), stimuli(prior)).0"),
    ("consume_another_sessions_notice", "reconstruct",
     "Row::OwnSelect(j) => gate::Stimulus::Select(j),",
     "Row::OwnSelect(j) => gate::Stimulus::Select(0),"),
    ("drop_an_original_public_record", "reconstruct",
     "Input::Original(r) => Some(Row::Seen(Public::Original(r))),",
     "Input::Original(r) => None,"),
)


def check(work):
    rank = runpy.run_path(str(PROOF / "padded-rank-joint-law/check.py"))
    driver = rank["load"]("causal_prompt_history_driver", rank["BOUNDARY_CHECK"])
    guard = PARENT / "check.py"
    reject = runpy.run_path(str(guard))["require_rejection"]
    sha = rank["sha"]
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    toolkit = rank["tools_identity"](verus)
    receipt = PARENT / "evidence.json"
    gate = PARENT / "gate.rs"
    source = HERE / "history.rs"
    predecessor = json.loads(receipt.read_bytes())["inputs_sha256"]
    pins = {str(path.relative_to(ROOT)): sha(path) for path in (receipt, source, Path(__file__).resolve())}
    for path in (guard, gate):
        key = str(path.relative_to(ROOT))
        pins[key] = predecessor[key]

    def validate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed input: {name}")

    validate()
    for path in (gate, source):
        shutil.copyfile(path, work / path.name)
    lib = work / "lib.rs"
    lib.write_text("pub mod gate;\npub mod history;\n")
    flags = [verus, "--edition=2021", "--crate-type", "lib", "--num-threads", "1",
             "--rlimit", "40", "--triggers-mode", "silent"]
    mode = ["--no-cheating", "--compile"]
    count = driver.strict([*flags, *mode, lib], work)
    rejected = []
    for label, target, old, new in CONTROLS:
        focus = [*flags, "--verify-only-module", "history", "--verify-function", target, lib]
        rejected.append(reject(driver, focus, work, work / source.name, label, target, old, new))
    validate()
    return dict(verified=count, rejected=rejected, strict_flags=mode,
                toolchain=toolkit, inputs_sha256=pins)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="padded-causal-prompt-history-") as directory:
        print(json.dumps(check(Path(directory)), indent=2, sort_keys=True))
