"""Compose the independently held client and service and check each direction's record origin."""
from pathlib import Path
import stage_separate_vectors as native

HERE = Path(__file__).resolve().parent
CRATE = "separate_record_origin"
SOURCE = HERE / (CRATE + ".rs")
CASES = HERE / "separate_round_vectors.rs.in"
INPUTS = (Path(__file__), SOURCE, CASES)
DEPS = ("query_driver", "wire_origin", "application_frame", "issued_inputs", "confined_boundary", "issued_outputs")
EXPECTED = "Separate endpoints completed the checked request and receipt schedule across independent return and delivery failures"
once = native.enrolled.once


def attach(work, entries):
    folder = work / CRATE
    folder.mkdir()
    root = folder / SOURCE.name
    root.write_bytes(SOURCE.read_bytes())
    entries[CRATE] = root, DEPS


def fixture(source):
    original = native.RUST.read_text()
    code = once(original, "        WrongReceiptAddress,",
                "        WrongReceiptAddress,\n        Round, RoundRequestFlush, RoundResponseFlush, RoundClientFlush, RoundWithheldReceipt,")
    code = once(code, "            let mut client_request =", CASES.read_text() + "\n            let mut client_request =")
    code = once(code, "            Schedule::WrongReceiptAddress,\n        ]", """            Schedule::WrongReceiptAddress,
            Schedule::Round, Schedule::RoundRequestFlush, Schedule::RoundResponseFlush,
            Schedule::RoundClientFlush, Schedule::RoundWithheldReceipt,
        ]""")
    source = once(source, original, code)
    anchor = '    println!("' + native.EXPECTED + '");'
    return once(source, anchor, anchor + '\n    println!("' + EXPECTED + '");')


CONTROLS = (
    ("associate_a_foreign_accepted_record", CRATE, SOURCE.name, None, "corresponding_record",
     "seen==sent ==> opened==record", "true ==> opened==record"),
    ("discard_server_receipt_on_client_flush_failure", CRATE, SOURCE.name, None, "returned_round",
     "Round{output,service_ack,", "Round{service_ack:if output.is_some(){service_ack}else{None},output,"),
    ("credit_wrong_direction_for_application_open", CRATE, SOURCE.name, None, "directions",
     "local.send_key()==channel.receive_key()", "local.send_key()==channel.send_key()"),
)
