"""Attach the service endpoint which knows only its own enrolled channel."""
from pathlib import Path
from stage_certified_socket import add, joined

HERE = Path(__file__).resolve().parent
SERVICE = HERE / "separate_service.rs.in"
INPUTS = (Path(__file__), SERVICE)


def attach(entries):
    source = entries["confined_boundary"][0].parent
    effects = source / "effects.rs"
    add(effects, "pub open spec fn assigned_packet<", SERVICE.read_text())
    composition = source / "composition.rs"
    code = composition.read_text()
    start = code.index("pub fn serve<T: Transport, H: Handler>")
    end = code.index("/// Construct and encrypt the exact authorized client request", start)
    anchor = "        old(handler).calls().len() <= final(handler).calls().len() <= old(handler).calls().len() + 1,"
    replacement = anchor + "\n        final(handler).calls()!=old(handler).calls() ==> final(handler).calls().len()>old(handler).calls().len(),"
    composition.write_text(code[:start] + joined.once(code[start:end], anchor, replacement) + code[end:])


MODULE = "effects::measured_prelude::owned"
CONTROLS = (
    ("accept_undelivered_server_receipt", "confined_boundary", "effects.rs", MODULE, "ServiceReceipt::accept",
     "if crate::same_digest(&receipt,&self.digest){Ok(())}", "if true{Ok(())}"),
    ("release_server_wait_on_failed_response_write", "confined_boundary", "effects.rs", MODULE, "SourceAuthorized::serve_stream",
     "Ok(())=>Ok(ServiceReceipt{ctx,digest:S::sha256(payload),brand:self.completed.brand}),",
     "Err(super::super::Error::Io)|Ok(())=>Ok(ServiceReceipt{ctx,digest:S::sha256(payload),brand:self.completed.brand}),"),
    ("serve_wrong_registered_stream", "confined_boundary", "effects.rs", MODULE, "SourceAuthorized::serve_stream",
     "if ctx!=self.completed.ctx || worker.req>61440", "if worker.req>61440"),
)
