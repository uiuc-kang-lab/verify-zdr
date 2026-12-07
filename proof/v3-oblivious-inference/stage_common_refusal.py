"""Use the same zero-sized post-decode error for every rejected genuine release."""
import argparse
from pathlib import Path

from stage import replace


def install(source):
    module = source/"tee/nitro/src/bin/public_notification/uniform_decode.rs"
    replace(module, '''    if !ready {
        return Err(std::io::Error::other("no addressed record at checkpoint").into());
    }
    if !complete {
        return Err("V3 channel failure".into());
    }
    if reply.disposition != v3_wire::ReplyDisposition::Answer {''', '''    let release = ready & complete & (reply.disposition == v3_wire::ReplyDisposition::Answer);
    if !release {''')
    replace(module, "            assert_eq!(result.is_ok(),expected.is_some());", """            if expected.is_none() {
                let error = result.as_ref().unwrap_err();
                assert!(error.is::<super::super::NoReply>());
                assert_eq!(std::mem::size_of_val(&**error), 0);
            }
            assert_eq!(result.is_ok(),expected.is_some());""")

    replace(module, "    #[test]\n    fn selects_all_sixteen_bytes()", """    #[test]
    fn channel_failures_and_wrong_width_share_the_refusal() {
        for (status, width) in [(1,0), (2,0), (3,0), (0,1), (0,17)] {
            for ready in [false, true] {
                let storage = SecretBuffer::new(RESPONSE_HEADER + width);
                let response = Response::from_adapter_parts(storage, status).unwrap();
                let error = finish(&response, ready, || -> std::io::Result<Vec<u8>> {
                    panic!("refused output opened")
                }).unwrap_err();
                assert!(error.is::<super::super::NoReply>());
            }
        }
    }

    #[test]
    fn selects_all_sixteen_bytes()""")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source", type=Path)
    install(cli.parse_args().source)
