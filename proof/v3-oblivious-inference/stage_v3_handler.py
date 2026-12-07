"""Expose the production handler output width and exact receipt outcome."""
from pathlib import Path
import sys

from stage_receipt_cursor import confirmation


def once(source, old, new):
    if source.count(old) != 1:
        raise ValueError(f"unexpected responder contract: {old}")
    return source.replace(old, new)


def stage(path):
    before = path.read_text()
    clause = "                            &&& old(handler).allowed(e.0,e.1,e.2)"
    source = once(before, clause, clause + "\n                            &&& e.1.len()==self.response_limit()")
    sealed = "confirmed::Result::SealRejected=>final(io).observed()==old(io).observed() && final(io).received()==inbound"
    source = once(source, sealed, sealed + " && op::zero(final(wire)@)")
    rejected = "confirmed::Result::ReceiptRejected=>final(io).observed()==old(io).observed()+final(wire)@"
    path.write_text(once(source, rejected + ",", rejected + """
                            && inbound.is_prefix_of(final(io).received()) && final(io).received().len()<=inbound.len()+36
                            && final(io).received()!=inbound+service_effects::frame(D::digest(final(wire)@.skip(4))@),"""))
    path = path.with_name("confirmed.rs")
    rejected = "Result::ReceiptRejected=>final(io).observed()==old(io).observed()+final(wire)@"
    path.write_text(once(path.read_text(), rejected + ",", rejected + """
                && old(io).received().is_prefix_of(final(io).received())
                && final(io).received().len()<=old(io).received().len()+36
                && final(io).received()!=old(io).received()+effects::frame(D::digest(final(wire)@.skip(4))@),"""))
    path = path.with_name("receipt.rs")
    path.write_text(confirmation(path.read_text(), once))


if __name__ == "__main__":
    stage(Path(sys.argv[1]))
