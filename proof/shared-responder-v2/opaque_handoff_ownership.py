"""Check the middle's erased public interface from an independent native crate."""
import json
import subprocess
import tempfile
from pathlib import Path

from flush_return_ownership import native_libraries

PROBES = (
    ("move_once", "fn once(h:Handoff)->Handoff { h }", None),
    ("read_unflushed_material", "fn peek(s:Slot) { let _ = s.retained; }", "E0616"),
    ("read_handoff_receive_key", "fn peek(h:Handoff)->[u8;32] { h.material.receive }", "E0616"),
    ("copy_private_handoff", "fn twice(h:Handoff)->(Handoff,Handoff) { (h,h) }", "E0382"),
    ("replace_provider_after_handoff", "fn replace<T>(h:Handoff,p:T) { h.into_service(p); }", "E0599"),
)


def ownership_controls(work, rustc, release):
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        directory = Path(tmp)
        deps = directory / "deps"
        deps.mkdir()
        libs = native_libraries(Path(release).resolve(), ("issued_outputs",), deps)
        path = directory / "ownership.rs"
        cmd = [rustc, "--edition=2021", "--crate-type=lib", "--emit=metadata", "--error-format=json",
               "-A", "warnings", "-L", f"dependency={deps}", "--extern", f"issued_outputs={libs['issued_outputs']}",
               "--out-dir", directory, path]
        for label, source, expected in PROBES:
            path.write_text("use issued_outputs::opaque_challenger::{Handoff,Slot};\n" + source + "\n")
            run = subprocess.run(cmd, cwd=directory, text=True, capture_output=True, timeout=60)
            errors = [item for line in run.stderr.splitlines() if (item := json.loads(line)).get("level") == "error"
                      and item.get("spans")]
            if expected is None:
                if run.returncode:
                    raise ValueError("ordinary affine handoff failed\n" + run.stderr)
            elif (not run.returncode or len(errors) != 1 or (errors[0].get("code") or {}).get("code") != expected
                  or not any(span["is_primary"] and Path(span["file_name"]) == path and span["line_start"] == 2
                             for span in errors[0]["spans"])):
                raise ValueError("different ordinary compiler outcome for " + label + "\n" + run.stderr)
    return sorted(label for label, _, code in PROBES if code)
