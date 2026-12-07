//! Linux cover admission helper. Both decisions return one byte and exit successfully.
mod owner_admission;
use std::io::{self, Read, Write};

fn run() -> io::Result<()> {
    let mut record = [0u8; 65];
    let mut input = io::stdin().lock();
    input.read_exact(&mut record)?;
    let mut extra = [0u8];
    loop {
        match input.read(&mut extra) {
            Ok(0) => break,
            Ok(_) => return Err(io::Error::from(io::ErrorKind::InvalidData)),
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(e),
        }
    }
    let mut output = io::stdout().lock();
    output.write_all(&[u8::from(owner_admission::admitted(&record))])?;
    output.flush()
}

fn main() {
    if run().is_err() { std::process::exit(1); }
}
