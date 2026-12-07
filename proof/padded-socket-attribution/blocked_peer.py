"""Run the socket enrollment fixture with a gate in the responder's final write."""
import json
from pathlib import Path
import runpy
import tempfile
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
base = runpy.run_path(str(HERE.parent / "padded-socket-enrollment/native.py"))
fixture, formal = base["fixture"], base["formal"]


def replay(work):
    proof = HERE.parent
    registry = work / "registry.rs"
    registry.write_text((proof / "padded-return-registry/registry.rs").read_text() + "\n" +
                        (proof / "padded-enrolled-exchange/exchange.rs").read_text().replace("//!", "//", 1))
    parent_install = fixture.formal.install

    def install(lib):
        article = parent_install(lib)
        formal.install(lib)
        return article

    rows = ["47 payload bytes then failure: client refused",
            "48 payload bytes: client established before writer returned failure",
            "flush pending: client established before flush returned failure"]
    with patch.object(fixture.formal, "install", install):
        rows = fixture.run(work, "blocked_reply_peer", (HERE / "blocked_peer.rs").read_text(),
                           [proof / "padded-private-submission/submission.rs", registry], rows)
    return {"rows":rows, "fixture_sha256":formal.sha(HERE / "blocked_peer.rs"),
            "socket_constructor_sha256":formal.sha(formal.HERE / "socket.rs")}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(replay(Path(work)), indent=2))
