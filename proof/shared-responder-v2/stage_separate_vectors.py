"""Add independent client and service stream vectors to the enrolled native fixture."""
from pathlib import Path

import stage_deferred_vectors as enrolled

HERE = Path(__file__).resolve().parent
RUST = HERE / "separate_endpoint_vectors.rs.in"
INPUTS = (Path(__file__), RUST)
EXPECTED = "Separate registered client and service exchanged only addressed bytes and independently accounted for failed writes, deliveries and receipts"


def fixture(source):
    insert = "    fn single(case: Case, d: &Deployment) {"
    source = enrolled.once(source, insert, RUST.read_text() + "\n" + insert)
    call = "    deferred_registered_cases::run(&d);"
    return enrolled.once(source, call, call + "\n    deferred_registered_cases::separate_endpoints::run(&d);"
                        + '\n    println!("' + EXPECTED + '");')
