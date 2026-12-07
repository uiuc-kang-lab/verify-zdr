"""Replay an actual measured enrollment inside each socket dispatcher."""
import json

import registered_submission_vectors as prior
from stage_protected_enrollment import HERE, once

VECTOR = HERE / "protected_enrollment_vectors.rs.in"
WORKER = HERE / "protected_worker_vectors.rs.in"
EXPECTED = "both dispatchers routed identical handshakes to their own enrolled workers, waited for pending enrollment and completed a concurrent honest receipt"


def honest_helpers(src, app):
    start = src.index("fn read<H: " + app + "::Checkpoint>")
    end = src.index("\n}", src.index("fn wire<H:", start)) + 2
    calls = src[start:end].replace("fn connect<", "pub(super) fn connect<").replace("fn wire<", "pub(super) fn wire<")
    start = src.index("impl<H: " + app + "::Checkpoint> ReadPackets for App<")
    end = src.index("\n}", start) + 2
    return """mod registered_honest {
use super::*;
use crate::routes::enrolled::{BindingProvider,Toy,Tagged};
type Protected<'p,'m,'w,H> = """ + app + """::Enrollments<App<'p,'m,'w,H>,BindingProvider,Toy,Tagged>;
""" + calls.replace("mut App<", "mut Protected<") + "\n" + src[start:end].replace("for App<", "for Protected<") + "\n}\n"


def fixture():
    src = prior.fixture()
    src = once(src, "mod enrolled {", "pub(crate) mod enrolled {")
    start = src.index("pub(crate) mod enrolled {")
    end = src.index("pub(super) fn connection(", start)
    enrolled = src[start:end]
    for name in ("Toy", "Secret", "BindingProvider", "Offered"):
        enrolled = once(enrolled, "struct " + name, "pub(crate) struct " + name)
    enrolled = once(enrolled, "struct ReceiptDigest;", WORKER.read_text() + "\nstruct ReceiptDigest;")
    src = src[:start] + enrolled + src[end:]
    body = VECTOR.read_text()
    src = once(src, "mod predicted {", honest_helpers(src, "owned_application") + body.replace("APP_CRATE", "owned_application").replace("/*prediction*/", "") + "\nmod predicted {")
    anchor = "use committed_application::socket_prediction::Prediction;"
    src = once(src, anchor, anchor + "\n" + honest_helpers(src, "committed_application") + body.replace("APP_CRATE", "committed_application").replace(
        "/*prediction*/", "Prediction{request_body:3,response_body:3},"))
    anchor = "    packet_arrival(&d,&model);"
    return once(src, anchor, f"    registry_run(&d,&model);\n    predicted::registry_run(&d,&model);\n    println!({json.dumps(EXPECTED)});\n" + anchor)
