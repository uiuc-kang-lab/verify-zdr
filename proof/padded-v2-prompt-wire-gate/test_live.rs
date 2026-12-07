//! Private control harness for native pipe tests.
mod live;

use live::{Decision, PromptGate};
use std::env;
use std::io::{self, BufRead, Write};
use std::os::fd::{FromRawFd, OwnedFd};

fn main() -> io::Result<()> {
    let args: Vec<String> = env::args().collect();
    let address: u64 = args[1].parse().unwrap();
    let fd: i32 = args[2].parse().unwrap();
    assert!(fd > 2);
    // The test parent transfers this inherited descriptor to the child.
    let reader = unsafe { OwnedFd::from_raw_fd(fd) };
    let mut output = io::stdout().lock();
    let mut gate = match PromptGate::new(address, reader) {
        Ok(gate) => gate,
        Err(error) => return writeln!(output, "error {:?}", error.kind()),
    };
    writeln!(output, "ready")?;
    output.flush()?;
    for command in io::stdin().lock().lines() {
        let command = command?;
        if command == "stop" {
            gate.stop();
            writeln!(output, "stopped")?;
        } else {
            let target = command.strip_prefix("select ").unwrap().parse().unwrap();
            match gate.select(target) {
                Ok(Decision::Wait) => writeln!(output, "wait")?,
                Ok(Decision::Request(0, true)) => writeln!(output, "accepted")?,
                Ok(Decision::Request(0, false)) => writeln!(output, "refused")?,
                Ok(Decision::Request(..)) => panic!("unexpected enrolled slot"),
                Err(error) => writeln!(output, "error {:?}", error.kind())?,
            }
        }
        output.flush()?;
    }
    Ok(())
}
