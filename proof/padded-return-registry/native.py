"""Run two separately signed padded sessions with interleaved receipt routing."""
import importlib.util
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent / "padded-private-return"
sys.path.insert(0, str(PARENT))
spec = importlib.util.spec_from_file_location("private_fixture", PARENT / "native.py")
fixture = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fixture)


def check(work):
    peer = HERE / "peer.rs"
    article = HERE / "registry.rs"
    rows = fixture.run(work, "registry_peer", peer.read_text(), [article],
                       ["socket=1 receipt=36 private=6 replay=0", "socket=0 receipt=36 private=5 replay=0"])
    inputs = [peer, article, HERE/"native.py", PARENT/"native.py", PARENT/"evidence.json"]
    return {"rows": rows, "inputs_sha256": {str(p.relative_to(HERE.parents[1])): fixture.formal.sha(p) for p in inputs}}


if __name__=="__main__":
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(check(Path(work)), sort_keys=True, indent=2))
