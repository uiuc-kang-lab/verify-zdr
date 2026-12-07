"""Verify exactly the selected private statement bytes before parsing them."""
from pathlib import Path
import runpy
import tempfile

GATE = Path(__file__).resolve().parents[2] / "tee/release/gate.py"


def read(selection, read_pin, parse):
    raw = read_pin(selection["statement_sha256"])
    with tempfile.TemporaryDirectory(prefix="v2-release-statement-") as directory:
        payload = Path(directory) / "statement.json"
        public = Path(directory) / "observer.pem"
        payload.write_bytes(raw)
        payload.with_suffix(".json.sig").write_bytes(read_pin(selection["signature_sha256"], 8192))
        public.write_bytes(read_pin(selection["observer_key_sha256"], 65_536))
        runpy.run_path(str(GATE))["verify_signature"](payload, public)
    return parse(raw)
