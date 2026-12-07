"""Run a standalone Noise peer against real and packet-game external service continuations."""
from pathlib import Path

import stage_deferred_vectors as enrolled

HERE = Path(__file__).resolve().parent
RUST = HERE / "opaque_peer_vectors.rs.in"
INPUTS = (Path(__file__), RUST)
EXPECTED = "An unregistered Snow peer matched the retained service and the private challenger continuation across request, response and receipt cuts"


def fixture(source):
    insert = "    fn single(case: Case, d: &Deployment) {"
    source = enrolled.once(source, insert, RUST.read_text() + "\n" + insert)
    call = "    deferred_registered_cases::run(&d);"
    return enrolled.once(source, call, call + "\n    deferred_registered_cases::opaque_peers::run(&d);"
                         + '\n    println!("' + EXPECTED + '");')
