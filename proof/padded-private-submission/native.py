"""Replay the held submission on fresh stock-profile Noise sessions."""
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PARENT = HERE.parent / "padded-private-request"
spec = importlib.util.spec_from_file_location("protected_fixture", PARENT / "native.py")
fixture = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fixture)


def check(work):
    manifest = ROOT / "tee/nitro/local-validation.json"
    reference = json.loads(manifest.read_bytes())
    model = reference["real_model_encrypted_session"]
    settings = {
        "ZDR_WEIGHTS": str(Path(os.environ.get("ZDR_WEIGHTS", ROOT / "target/original-first-release/unsigned-inputs/image/model.bf16")).resolve()),
        "TOKENIZER_SHA256": reference["tokenizer_sha256"],
        "MODEL_SHA256": model["model_sha256"],
    }
    if (model["fixture"], model["max_new_tokens"], model["expected_response"]) != ("What is 2 + 2?", 8, "2 + 2 = 4."):
        raise ValueError("changed reference question")
    if not Path(settings["ZDR_WEIGHTS"]).is_file():
        raise ValueError("provide the reference model in ZDR_WEIGHTS")
    # The shared protected-queue runner normally builds a mock-only handler.
    # Its staging, signer, credential verification and execution stay identical.
    def model_command(command, **kwargs):
        if command[:2] == ["cargo", "build"]:
            command = list(command)
            option = command.index("--features") + 1
            if command[option] != "snow/use-getrandom":
                raise ValueError("changed fixture feature set")
            command[option] = "snow/use-getrandom,service"
        return subprocess.check_output(command, **kwargs)

    with patch.dict(os.environ, settings), patch.object(
        fixture.fixture, "subprocess", SimpleNamespace(check_output=model_command)
    ):
        rows = fixture.run(work, "retained_submission_peer", (HERE / "peer.rs").read_text(), [HERE / "submission.rs"], [
            "short_prompt request=16425 response=61474 receipt=36",
            "longer_prompt request=16425 response=61474 receipt=36",
            "short_receipt request=16425 response=61474 receipt=35",
            "wrong_socket request=16425 response=61474 receipt=0",
            "bad_tokens rejected",
            "qwen3 request=16425 response=61474 receipt=36",
        ])
    files = [HERE / "native.py", HERE / "peer.rs", HERE / "submission.rs", HERE / "evidence.json",
             PARENT / "native.py", PARENT / "check.py", PARENT / "request.rs", PARENT / "evidence.json",
             manifest, ROOT / "tee/nitro/src/inference.rs", ROOT / "tee/producer/src/lib.rs", ROOT / "tee/Cargo.lock",
             HERE.parent / "padded-session-replay/evidence.json",
             HERE.parent / "padded-private-return/native.py", HERE.parent / "padded-private-return/native-evidence.json"]
    return dict(rows=rows, model_sha256=settings["MODEL_SHA256"], tokenizer_sha256=settings["TOKENIZER_SHA256"],
                private_reference_answer=model["expected_response"], inputs_sha256={str(p.relative_to(ROOT)):fixture.formal.parent.sha(p) for p in files})


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(tmp)), indent=2, sort_keys=True))
