"""Stage the x86 response-slot candidate on the authenticated padded protocol."""
import argparse
from pathlib import Path
import runpy
import shutil

HERE = Path(__file__).resolve().parent


def stage(output):
    base = runpy.run_path(str(HERE.parent / "stage.py"))
    base["stage"](output)
    protocol = output / "tee/nitro/src/protocol.rs"
    source = protocol.read_text()
    start = "    match ready.serve::<_,_,ReceiptHash>(&mut io,producer,"
    end = "response.as_mut_slice(),tx.as_mut_slice(),&mut wire) {"
    if source.count(start) != 1 or source.count(end) != 1:
        raise ValueError("different padded service response path")
    source = source.replace(start, """    let mut gate = release_slot::ReleaseSlot::new(stream, incoming.len());
    let mut gated_io = Checked::new(StreamIo(&mut gate));
    let outcome = ready.serve::<_,_,ReceiptHash>(&mut gated_io,producer,""")
    source = source.replace(end, """response.as_mut_slice(),tx.as_mut_slice(),&mut wire);
    gate.wait_if_armed();
    match outcome {""")
    protocol.write_text(source + '\n#[cfg(feature="service")]\n#[path="release_slot.rs"]\nmod release_slot;\n')
    shutil.copyfile(HERE / "release_slot.rs", protocol.with_name("release_slot.rs"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    stage(parser.parse_args().output)
