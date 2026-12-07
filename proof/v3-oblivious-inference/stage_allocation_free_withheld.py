"""Stage a zero-sized ordinary checkpoint refusal in the uniform-decoding client."""
import argparse
from pathlib import Path

from stage import replace


def install(source):
    module = source/"tee/nitro/src/bin/public_notification/uniform_decode.rs"
    replace(module, "use zeroize::Zeroizing;", """use zeroize::Zeroizing;

#[derive(Debug)]
struct NoCheckpoint;

impl std::fmt::Display for NoCheckpoint {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("no addressed record at checkpoint")
    }
}

impl std::error::Error for NoCheckpoint {}""")
    replace(module,'Err(std::io::Error::other("no addressed record at checkpoint").into())',
            'Err(Box::new(NoCheckpoint))')
    replace(module,'            assert_eq!(result.is_ok(),expected.is_some());','''            if !ready {
                let error = result.as_ref().unwrap_err();
                assert!(error.is::<NoCheckpoint>());
                assert_eq!(std::mem::size_of_val(&**error), 0);
                assert_eq!(error.to_string(), "no addressed record at checkpoint");
            } else if expected.is_none() {
                assert!(result.as_ref().unwrap_err().is::<super::super::NoReply>());
            }
            assert_eq!(result.is_ok(),expected.is_some());''')


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source", type=Path)
    install(cli.parse_args().source)
