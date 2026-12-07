"""Use inline ciphertext storage at the V3 response limit in the direct-frame client."""
from pathlib import Path
import argparse

from stage import replace


def install(source):
    protocol=source/"tee/nitro/src/protocol.rs"
    replace(protocol, "    let mut response_wire=vec![0;r+34];", """    const STANDARD: usize = confined_inference::v3_wire::RESPONSE_BYTES;
    let mut fixed = [0u8; STANDARD + 34];
    let mut dynamic;
    let response_wire: &mut [u8] = if r == STANDARD {
        &mut fixed
    } else {
        dynamic = vec![0; r + 34];
        &mut dynamic
    };""")
    replace(protocol, "pending.read_and_deliver::<_,ReceiptHash>(&mut io,&mut response_wire,",
            "pending.read_and_deliver::<_,ReceiptHash>(&mut io,response_wire,")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source",type=Path)
    install(cli.parse_args().source)
