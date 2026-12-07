"""Feed three genuine TCP traces to the verified addressed Rust reader."""
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import tempfile
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("workers_fixture", HERE.parent / "padded-two-starts/native.py")
fixture = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fixture)


def peer(source):
    once = fixture.pooled.formal.once
    source = once(source, "struct Labels {calls:", "struct Labels {writes:[Vec<u8>;2],reads:[Vec<u8>;2],calls:")
    source = once(source, "impl effects::Io for Wire {", "impl Wire {")
    for old, new in [("fn write_all(", "fn raw_write("), ("fn read_exact(", "fn raw_read("), ("fn flush(", "fn raw_flush(")]:
        source = once(source, old, new)
    return source + (HERE / "capture.rs").read_text()


def check(work):
    toolkit = Path(os.environ["ZDR_VERUS"]).resolve().parent
    exe = work / "captured_driver"
    subprocess.run(["rustc", "--edition=2021", "--crate-name", "captured_driver", "-L", f"dependency={toolkit}",
                    "--extern", f"vstd={toolkit}/libvstd.rlib", HERE / "captured-driver.rs", "-o", exe], check=True)
    expected = ["3 locally signed TCP sessions, 5 phases each, 21 addressed reads"]
    with patch.dict(os.environ, {"FV_ROSTER_OBSERVER": str(exe)}):
        return fixture.run(work, "captured_worker_views", peer, expected,
                           [HERE / n for n in ["captured.py", "capture.rs", "captured-driver.rs", "driver.rs", "routing.rs"]])


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(check(Path(work)), indent=2, sort_keys=True))
