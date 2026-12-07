"""Build the addressed decoder variant that receives a receipt byte and a frozen record."""
from pathlib import Path

from stage import replace


def install(source):
    replace(source, "    let mut record = [0; v3_wire::RESPONSE_BYTES];\n    if io::stdin().lock().read_exact(&mut record).is_err() {", """    let mut frame = [0u8; 17];
    if io::stdin().lock().read_exact(&mut frame).is_err() {""")
    replace(source, "    let mut bytes = [0; v3_wire::DELIVERY_CAPACITY];", """    let record = select_record(&frame);
    let mut bytes = [0; v3_wire::DELIVERY_CAPACITY];""")
    replace(source, "fn main() {", """#[inline(never)]
fn select_record(frame: &[u8; 17]) -> [u8; 16] {
    // Only an exact one can release the snapshot, even for an invalid receipt.
    let mask = std::hint::black_box(0u8.wrapping_sub(u8::from(frame[0] == 1)));
    let mut result = *b"V3A1\\0\\0\\0\\0\\0\\0\\0\\0\\0\\0\\0\\0";
    for (dst, src) in result.iter_mut().zip(&frame[1..]) {
        *dst ^= (*dst ^ *src) & mask;
    }
    result
}

fn main() {""")


if __name__ == "__main__":
    import argparse
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source", type=Path)
    cli.add_argument("--balanced-write", action="store_true")
    args = cli.parse_args()
    install(args.source)
    if args.balanced_write:
        original = Path(__file__).with_name("addressed_exit.rs").read_text()
        start = original.index("#[inline(never)]\nfn write_and_exit(")
        stop = original.index("#[inline(always)]\nfn exit(", start)
        replace(args.source, original[start:stop], Path(__file__).with_name("balanced_write.rs").read_text()+"\n")
