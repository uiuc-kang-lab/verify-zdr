"""Join a closed registered seat and its issued worker to the actual flushed V2 socket."""
from pathlib import Path

import check_joined_issuer as joined

HERE = Path(__file__).resolve().parent
IDENTITY = HERE / "source_seat_identity.rs.in"
ROUTE = HERE / "source_seat_route.rs.in"
SOCKET = HERE / "source_seat_socket.rs.in"
PROBE = HERE / "source_seat_probe.rs.in"
CASES = HERE / "source_seat_vectors.rs.in"
INPUTS = (Path(__file__), IDENTITY, ROUTE, SOCKET, PROBE, CASES)
EXPECTED = "Certified sockets waited for the returning flush and matched the registered release in both variants"
APP_METHODS = ("IssuerParts::reserve_origin", "IssuerParts::certify_origin", "IssuerParts::source_owner",
               "IssuerParts::take_certified")
METHODS = {"confined_boundary": ("SourceSeat::for_context", "SourceAuthorized::socket_identity"),
           "run_custody": ("Writing::certificate_owner",), **dict.fromkeys(joined.APPS, APP_METHODS)}

# The enclosing parent graph stages each dependency once, including its application and loan contracts.
# The selected body list gives the expected increments for a subsequent full strict graph replay.
def add(path, anchor, body):
    text = path.read_text()
    if body.strip() in text:
        raise ValueError("certified socket source already attached to " + str(path))
    path.write_text(joined.once(text, anchor, body + "\n" + anchor))


def attach(entries):
    boundary = entries["confined_boundary"][0].with_name("effects.rs")
    add(boundary, "pub open spec fn assigned_packet<", IDENTITY.read_text())
    custody = entries["run_custody"][0]
    add(custody, "#[cfg(verus_keep_ghost)] use confined_boundary::composition::Transport as _;", ROUTE.read_text())
    for name in joined.APPS:
        root = entries[name][0]
        add(root.with_name("protected_enrollment.rs.in"), "pub enum Handoff", SOCKET.read_text())


def attach_native(entries):
    for name in joined.APPS:
        add(entries[name][0], 'include!("protected_enrollment.rs.in");', PROBE.read_text())


def fixture(source):
    body = CASES.read_text()
    source = joined.once(source, "mod predicted {",
                         body.replace("APP_CRATE", joined.APPS[0]).replace("/*prediction*/", "") + "\nmod predicted {")
    anchor = "use committed_application::socket_prediction::Prediction;"
    prediction = "Prediction{request_body:3,response_body:3},"
    source = joined.once(source, anchor, anchor + "\n" + body.replace("APP_CRATE", joined.APPS[1]).replace("/*prediction*/", prediction))
    anchor = "    canonical_cases(&d);"
    return joined.once(source, anchor, f'    certified_socket_cases(&d,&model);\n    predicted::certified_socket_cases(&d,&model);\n    println!("{EXPECTED}");\n' + anchor)


# Each source mutation below failed the stated function's original contract in the selected run.
CONTROLS = (
    ("reserve_wrong_source_context", joined.APPS[0], APP_METHODS[0],
     "if !seat.for_context(ctx){return None;}", "let _=seat.for_context(ctx);"),
    ("attach_foreign_closed_row", joined.APPS[0], APP_METHODS[1],
     " || self.rows[seat.slot].0!=seat.ctx", ""),
    ("select_wrong_socket_context", joined.APPS[1], APP_METHODS[2],
     "writing.certificate_owner(c.ctx,&c.auth)", "writing.certificate_owner(usize::MAX,&c.auth)"),
    ("handoff_wrong_destination", joined.APPS[1], APP_METHODS[3],
     "self.app.take_external(c.ctx,Destination::Registered(owner))", "self.app.take_external(c.ctx,Destination::PublicModel)"),
)
