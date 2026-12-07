"""Use the two raw issuer admission operations in one shared V2 crate."""
from pathlib import Path
import shutil

import check_joined_issuer as joined

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "issuer_submission.rs"
VECTORS = HERE / "issuer_submission_vectors.rs"
INPUTS = (Path(__file__), SOURCE, VECTORS)
EXPECTED = "335 raw submissions matched the Context and ResponderFlight admission rules"
CONTROLS=(
    ('one_based_as_local','local','Some((i-1) as usize)','Some(i as usize)'),
    ('accept_stale_cursor','admit_context','if ctx==0 || prior!=ctx as u128{return None;}','if ctx==0{return None;}'),
    ('accept_other_session','admit_responder','let (Input::ResponderFlight,Address::Session(i,1),Fields::Peer(point,tag))','let (Input::ResponderFlight,Address::Session(i,_),Fields::Peer(point,tag))'),
    ('discard_raw_point','admit_responder','first[..32].copy_from_slice(point);first[32..].copy_from_slice(tag);','first[32..].copy_from_slice(tag);'),
    ('return_other_challenge','ContextCall::parts','{ (self.ctx,self.nonce) }','{ (self.ctx,[0;32]) }'),
    ('return_other_first','ResponderCall::parts','{ (self.ctx,self.first) }','{ (self.ctx,[0;48]) }'),
    ('issue_in_context_zero','ContextCall::issue','queued.context(self.ctx,&self.nonce)','queued.context(0,&self.nonce)'),
    ('respond_to_other_first','ResponderCall::respond','owned::row_respond(offered,self.ctx,&self.first)','owned::row_respond(offered,self.ctx,&[0;48])'),
)


def attach(entries):
    root, deps = entries["issued_outputs"]
    if not {"confined_boundary", "issued_inputs", "query_driver", "wire_origin"}.issubset(deps):
        raise ValueError("different dependencies for the raw issuer submission")
    path = root.with_name(SOURCE.name)
    if path.exists():
        raise ValueError("raw issuer admission already attached")
    shutil.copyfile(SOURCE, path)
    anchor = "pub mod issued_public;"
    root.write_text(joined.once(root.read_text(), anchor, anchor + "\npub mod issuer_submission;"))


def attach_native(entries):
    root = entries["issued_outputs"][0]
    code = joined.once(VECTORS.read_text(), "use issuer_submission::{", "use super::issuer_submission::{")
    code = joined.once(code, "fn main() {", "pub fn run() {")
    dest = root.with_name(VECTORS.name)
    if dest.exists():
        raise ValueError("raw issuer vectors already attached")
    dest.write_text(code)
    anchor = "pub mod issuer_submission;"
    root.write_text(joined.once(root.read_text(), anchor, anchor + "\npub mod issuer_submission_vectors;"))


def native_adapter(source):
    # Both getters inspect the submission delivered to RawPort::exchange itself.
    context = """            (Input::Context, Address::Context(i), Fields::Issue(cursor, ch)) => {
                if cursor
                    != if i == 1 {
                        Cursor::Genesis
                    } else {
                        Cursor::NextResponder(i - 1)
                    }
                {
                    return None;
                }
                let (expected, e) = bank.enrolled.take()?;
                if expected != *ch {"""
    replacement = """            (Input::Context, _, _) => {
                let (context, ch) = issued_outputs::issuer_submission::admit_context(arg)?.parts();
                let i = context as u128 + 1;
                let (expected, e) = bank.enrolled.take()?;
                if expected != ch {"""
    source = joined.once(source, context, replacement)
    source = joined.once(source, "owned::context_packet(e, ch)", "owned::context_packet(e, &ch)")
    source = joined.once(source, "Issued::Ready(frame(ch), frame(&offer))", "Issued::Ready(frame(&ch), frame(&offer))")
    responder = """            (Input::ResponderFlight, Address::Session(i, 1), Fields::Peer(point, tag)) => {
                let (ctx, offered) = bank.offered.take()?;
                if (ctx as u128) + 1 != i {
                    return None;
                }
                let first: [u8; 48] = [point, tag].concat().try_into().ok()?;"""
    replacement = """            (Input::ResponderFlight, _, _) => {
                let (admitted, first) = issued_outputs::issuer_submission::admit_responder(arg)?.parts();
                let (ctx, offered) = bank.offered.take()?;
                if ctx != admitted {
                    return None;
                }"""
    return joined.once(source, responder, replacement)
