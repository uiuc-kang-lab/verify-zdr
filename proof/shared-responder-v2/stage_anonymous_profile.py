"""Install the checked public checkpoint from the real run's selected model epoch."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
PENDING = HERE / "anonymous_pending.rs.in"
MODEL = HERE / "anonymous_model.rs.in"
ROUTE = HERE / "anonymous_route.rs.in"
SELECTED = HERE / "anonymous_selected.rs"
INPUTS = (Path(__file__), PENDING, MODEL, ROUTE, SELECTED)


def append(path, source, both):
    original = path.read_text()
    if original.count(both) != 1:
        raise ValueError("different selected route source " + str(path))
    path.write_text(original + "\n" + source.read_text())


def attach_crate(name, entries):
    root = entries[name][0]
    if name == "issued_outputs":
        append(root.with_name("opaque_challenger.rs"), PENDING, "pub struct RecordSlot<")
    elif name == "public_external":
        append(root, MODEL, "pub struct ModelEpoch<")
    elif name == "run_custody":
        append(root, ROUTE, "pub enum Prepared<")
    elif name == "owned_application":
        old = "pub mod selected_producer;"
        orig = root.read_text()
        if orig.count(old) != 1:
            raise ValueError("different measured checkpoint module")
        root.write_text(orig.replace(old, old + "\npub mod anonymous_selected;"))
        root.with_name(SELECTED.name).write_bytes(SELECTED.read_bytes())


def attach(entries):
    for name in ("issued_outputs", "public_external", "run_custody", "owned_application"):
        attach_crate(name, entries)


CONTROLS = (
    ("reuse_pending_for_another_first","issued_outputs","opaque_challenger.rs","opaque_challenger","Program::adopt",
     " || !same_bytes(&material.first,first)", ""),
    ("load_another_model_epoch","run_custody","run_custody.rs",None,"Run::anonymous_profile",
     "let Some(i)=locate(&self.seats,ctx) else", "let Some(i)=locate(&self.seats,0) else"),
    ("spend_selected_material_at_another_address","run_custody","run_custody.rs",None,"Run::anonymous_traffic",
     "p.adopt(w.pending,ctx,first)", "p.adopt(w.pending,0,first)"),
    ("accept_an_unapproved_selected_checkpoint","owned_application",SELECTED.name,"anonymous_selected","anonymous",
     "policy::same_bytes(&m.approved_checkpoint(),&MODEL_SHA256)", "policy::same_bytes(&MODEL_SHA256,&MODEL_SHA256)"),
    ("replace_authenticated_model_response_cap","owned_application",SELECTED.name,"anonymous_selected","anonymous",
     "(model::MAX_INPUT+8) as u32,model::MAX_OUTPUT as u32", "(model::MAX_INPUT+8) as u32,0"),
)
