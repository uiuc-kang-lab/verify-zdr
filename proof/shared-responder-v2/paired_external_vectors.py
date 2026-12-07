"""Drive two application dispatchers one observable socket action at a time."""
import json
from pathlib import Path

import external_socket_vectors as sockets
from stage_external_socket import once

VECTOR = Path(__file__).resolve().with_name("paired_external_vectors.rs.in")
EXPECTED = ("four paired external sockets, first differing byte at offset 11, different route eligibility "
            "and two receipts under independently supplied keys")


def fixture():
    src = sockets.fixture()
    lane = "impl Lane {\n    pub(super) fn epoch"
    src = once(src, lane, """impl Lane {
    pub(super) fn set_keys(&mut self, rx:u8, tx:u8) {
        self.rx = rx;
        self.tx = tx;
    }
    pub(super) fn epoch""")
    prediction = "use committed_application::socket_prediction::Prediction;"
    src = once(src, prediction, prediction + "\n" + VECTOR.read_text())
    mixed = "    mixed_external(&d,&model);"
    return once(src, mixed, f"""    predicted::paired_external(&d,&model);
    println!({json.dumps(EXPECTED)});
{mixed}""")
