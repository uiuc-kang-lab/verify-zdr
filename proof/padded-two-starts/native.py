"""Run successive locally signed peers, using the first socket prefix at the second start."""
import importlib.util
import json
from pathlib import Path
import tempfile
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
spec = importlib.util.spec_from_file_location("pooled_fixture", PROOF / "padded-socket-completion/native.py")
pooled = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pooled)


def run(work, name, peer_source, expected, files):
    fixture = pooled.previous.fixture
    once = pooled.formal.once
    enrollment = pooled.previous.HERE / "peer.rs"
    io = PROOF / "padded-socket-request-stop/peer.rs"
    connect = enrollment.read_text().split("fn main()")[0].split("fn connection()")[1]
    connect = "fn connection(mode:Mode,stats:Arc<Mutex<Labels>>,nonce:[u8;32])" + connect
    for old, new in [("let service=std::thread::spawn", "let server_stats=stats.clone();let service=std::thread::spawn"),
                     ("Wire(server)", "Wire::new(server,false,mode,server_stats)"),
                     ("Wire(client)", "Wire::new(client,true,mode,stats)"), ("expected,[9;32]", "expected,nonce")]:
        connect = once(connect, old, new)
    connect = connect.replace("Duration::from_secs(15)", "Duration::from_secs(120)")
    peer = once(io.read_text().split("fn main()")[0], "// QUALIFIED_TCP_CONNECTION", connect)
    peer = peer_source(peer)
    registry = PROOF / "padded-return-registry/registry.rs"
    exchange = PROOF / "padded-enrolled-exchange/exchange.rs"
    combined = work / "registry.rs"
    combined.write_text(registry.read_text() + "\n" + exchange.read_text().replace("//!", "//", 1))
    original = fixture.formal.install

    def install(lib):
        article = original(lib)
        pooled.previous.formal.install(lib)
        pooled.formal.append(lib)
        return article

    with patch.object(fixture.formal, "install", install):
        rows = fixture.run(work, name, peer, [PROOF / "padded-private-submission/submission.rs", combined], expected)
    paths = [enrollment, io, registry, exchange, *files, HERE / "native.py",
             PROOF / "padded-socket-request-stop/native-evidence.json", pooled.HERE / "native.py"]
    return {"rows": rows, "inputs_sha256": {str(p.relative_to(ROOT)): pooled.formal.sha(p) for p in paths}}


def replay(work):
    source = HERE / "peer.rs"
    expected = ["first=3 second_read=11 second_released=false", "first=16425 second_read=16425 second_released=true"]
    return run(work, "successive_workers", lambda peer: peer + source.read_text(), expected, [source])


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(replay(Path(work)), indent=2, sort_keys=True))
