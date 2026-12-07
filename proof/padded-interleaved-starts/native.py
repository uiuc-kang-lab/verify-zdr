"""Suspend one actual response write while a second local worker runs."""
import importlib.util
import json
from pathlib import Path
import tempfile

HERE = Path(__file__).resolve().parent
parent = HERE.parent / "padded-two-starts"
spec = importlib.util.spec_from_file_location("successive", parent / "native.py")
successive = importlib.util.module_from_spec(spec)
spec.loader.exec_module(successive)


def peer(source):
    once = successive.pooled.formal.once
    source = once(source, "struct Labels {calls:", "struct Labels {gate:Option<Gate>,response:usize,calls:")
    source = once(source, "fn write_all(&mut self,b:&[u8])->bool{", """fn write_all(&mut self,b:&[u8])->bool{
        if !self.client && self.flushes==2 && b.len()==61474 {
            return gated_response(self,b);
        }""")
    helpers = (parent / "peer.rs").read_text().split("fn launch(")[0]
    return source + helpers + (HERE / "peer.rs").read_text()


if __name__ == "__main__":
    rows = ["A_request=16425 B_read=11 A_response=0 A_release=false",
            "A_request=16425 B_read=16425 A_response=61474 A_release=true"]
    inputs = [HERE / "native.py", HERE / "peer.rs", parent / "peer.rs"]
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(successive.run(Path(tmp), "interleaved_workers", peer, rows, inputs), indent=2, sort_keys=True))
