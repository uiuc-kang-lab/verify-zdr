"""Stage the linear issuer mailbox and the development-only raw port that drives it."""
from pathlib import Path

import check_socket_origin as origin

HERE = Path(__file__).resolve().parent
MAIL = HERE / "issuer_mailbox.rs"
SLOT = HERE / "issuer_issue_slot.rs.in"
ADAPTER = HERE / "live_mailbox.rs"
VECTORS = HERE / "live_mailbox_vectors.rs.in"
INPUTS = (Path(__file__), MAIL, SLOT, ADAPTER, VECTORS)
APPS = origin.stage.APPS
DELTAS = {"issued_outputs": 9, **dict.fromkeys(APPS, 1)}
EXPECTED = "Both live typed mailboxes reached certified worker responses and receipts across reverse completions and write stops"
CONTROLS = (
    ("mail_assign_context_zero", "issued_outputs", MAIL.name, "issuer_mailbox", "Mail::context",
     "match call.issue(queued)", "match queued.context(0,&ch)"),
    ("mail_accept_different_advertised_offer", "issued_outputs", MAIL.name, "issuer_mailbox", "Mail::take_issue",
     " || !confined_boundary::policy::same_bytes(wire,advertised)", ""),
    ("mail_substitute_peer_first", "issued_outputs", MAIL.name, "issuer_mailbox", "Mail::peer",
     "call.respond(offered)?", "owned::row_respond(offered,ctx,&[0u8;48])?"),
    ("mail_take_other_pending_context", "issued_outputs", MAIL.name, "issuer_mailbox", "Mail::take_second",
     "Command::Responded(id,_) if *id==ctx", "Command::Responded(_,_)"),
    ("mail_assign_wrong_scheduler_slot", APPS[0], SLOT.name, None, "IssuerParts::issue_slot",
     "self.rows.push((*ctx,Enrollment::Waiting))", "self.rows.push((0,Enrollment::Waiting))"),
)


def add_module(root, anchor, declaration, source):
    target = root.with_name(source.name)
    if target.exists():
        raise ValueError("module already staged at " + str(target))
    root.write_text(origin.joined.once(root.read_text(), anchor, anchor + "\n" + declaration))
    target.write_text(source.read_text())


def attach(entries):
    add_module(entries["issued_outputs"][0], "pub mod issuer_submission;", "pub mod issuer_mailbox;", MAIL)
    for name in APPS:
        add_module(entries[name][0], 'include!("protected_enrollment.rs.in");', f'include!("{SLOT.name}");', SLOT)


def attach_native(entries):
    for name in APPS:
        add_module(entries[name][0], 'include!("protected_enrollment.rs.in");', "pub mod live_mailbox;", ADAPTER)


def fixture(source):
    cases = VECTORS.read_text()
    fixed = cases.replace("APP_CRATE", APPS[0]).replace("/*prediction*/", "")
    predicted = cases.replace("APP_CRATE", APPS[1]).replace("/*prediction*/", "Prediction{request_body:3,response_body:3},")
    source = origin.joined.once(source, "mod predicted {", fixed + "\nmod predicted {")
    anchor = "use committed_application::socket_prediction::Prediction;"
    source = origin.joined.once(source, anchor, anchor + "\n" + predicted)
    anchor = "    issued_outputs::issuer_submission_vectors::run();"
    return origin.joined.once(source, anchor, "    live_mailbox_cases(&d,&model);\n    predicted::live_mailbox_cases(&d,&model);\n" + f'    println!("{EXPECTED}");\n' + anchor)
