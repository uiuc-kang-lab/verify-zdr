"""Add fixed, post-close timing telemetry to the development slot build."""
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent


def change(path, replacements):
    source = path.read_text()
    for before, after in replacements:
        if source.count(before) != 1:
            raise ValueError(f"changed instrumentation anchor in {path.name}: {before}")
        source = source.replace(before, after)
    path.write_text(source)


def stage(output):
    runpy.run_path(str(HERE.parent / "stage.py"))["stage"](output)
    src = output / "tee/nitro/src"
    slot = src / "release_slot.rs"
    change(slot, [
        ("self.deadline = Some(Instant::now() + RESPONSE_DELAY);",
         "let anchor = Instant::now();\n                mark(0, anchor);\n                self.deadline = Some(anchor + RESPONSE_DELAY);"),
        ("self.released = true;", "mark(2, Instant::now());\n            self.released = true;"),
        ("        self.wait_if_armed();\n        self.stream.write(bytes)",
         "        let first = !self.released;\n        if first { mark(1, Instant::now()); }\n"
         "        self.wait_if_armed();\n        if first { mark(3, Instant::now()); }\n        self.stream.write(bytes)"),
    ])
    with slot.open("a") as out:
        out.write((HERE / "clock.rs").read_text())
    with (src / "protocol.rs").open("a") as out:
        out.write('\n#[cfg(feature="service")]\npub fn diagnostic_clock() -> [u8; 32] { release_slot::report() }\n')
    call = "protocol::serve_model(&mut stream,identity,&mut nsm,Box::new(NsmResolver),&mut producer)"
    change(src / "bin/service.rs", [(call + "?;", """let result = """ + call + """;
    drop(stream);
    let report = protocol::diagnostic_clock();
    let mut collector = vsock::VsockStream::connect_with_cid_port(libc::VMADDR_CID_HOST, 5051)?;
    std::io::Write::write_all(&mut collector, &report)?;
    result?;""")])


if __name__ == "__main__":
    stage(Path(sys.argv[1]))
