"""Verify the consuming handoff from the encoded V2 offer to the packet receiver."""
import json
import os
from pathlib import Path
import runpy
import shutil
import tempfile

from packet_projection import verify
from packet_session import ARCHIVE, session
from response_ready import HERE, RANK


def amend(path, edits):
    src = path.read_text()
    for old, new, count in edits:
        if src.count(old) != count:
            raise ValueError(f"changed source in {path.name}: {old}")
        src = src.replace(old, new)
    path.write_text(src)


SHARED = HERE.parent / "shared-responder-v2"
SPLIT = SHARED / "issued_split.rs.in"
AGREEMENT = SHARED / "registered_client_agreement.rs.in"
INITIATOR = SHARED / "registered_client_acceptance.rs.in"
KEYS = HERE.parent / "approved-issuer-transport/keys.rs.in"


def freshness(src):
    # Carry a provider-specific invariant through the existing generic return API.
    # The selected Noise provider proves it in both branches that construct channels.
    amend(src / "handshake.rs", [
        ("type Transport: Transport;", "type Transport: Transport;\n    spec fn unused(t:Self::Transport)->bool;", 1),
        ("Some(t) => t.session() == self.session()", "Some(t) => Self::unused(t) && t.session() == self.session()", 1),
        ("Some(t) => t.session() == state.session()", "Some(t) => H::unused(t) && t.session() == state.session()", 2),
    ])
    amend(src / "server.rs", [("Some((t,q,r))=>t.session()", "Some((t,q,r))=>H::unused(t) && t.session()", 1)])
    amend(src/"server.rs", [("ensures started.session().key@==encoded.subrange(4,36),",
         "ensures offer::word(encoded,164)==request, offer::word(encoded,168)==response, started.session().key@==encoded.subrange(4,36),", 1)])
    flags = "!c.failed() && !c.send_used() && !c.receive_used() && c.open_calls()==0 && c.seal_calls()==0"
    # The first predicate records the original initiate call's successful write.
    initial = INITIATOR.read_text().split("pub open spec fn from_initiate", 1)[1]
    initial = "pub open spec fn from_initiate" + initial.split("pub proof fn accepts_issued_second", 1)[0]
    witnesses = "\n".join((SPLIT.read_text(), initial, AGREEMENT.read_text(), KEYS.read_text()))
    amend(src / "client.rs", [
        ("Some(c) => c.valid() && c.approval()", "Some(c) => H::unused(c.transport()) && c.valid() && c.approval()", 1),
        ("ensures approval_matches::<P>(expected,encoded,nonce,result.approval()),",
         "ensures result.first()==first, approval_matches::<P>(expected,encoded,nonce,result.approval()),", 1),
    ])
    ephemeral_width = "ephemeral.len()==32 && P::public_model(ephemeral).len()==32"
    origin = "derived_server_keys(c,r.private(),ck1,h1,e,ck2,h2)"
    amend(src / "noise_nk.rs", [
        ("c.send_counter()==0,c.receive_counter()==0,!c.failed()",
         "c.open_calls()==0,c.seal_calls()==0,c.send_counter()==0,c.receive_counter()==0,!c.failed()", 1),
        ("match result {Ok(n)=>n<=final(plaintext).len() && !old(self).failed()",
         "result.is_ok() == (!old(self).failed() && !old(self).receive_used() && 16<=ciphertext.len()<=65535 && old(plaintext).len()>=ciphertext.len()-16 && old(self).incoming(ciphertext@).is_some()),\n            match result {Ok(n)=>!final(self).failed() && n==ciphertext.len()-16 && n<=final(plaintext).len() && !old(self).failed()", 1),
        ("/// The compatibility handshake API", witnesses + "\n/// The compatibility handshake API", 1),
        ("&& ephemeral.len()==32\n", "&& " + ephemeral_width + "\n", 1),
        ("ok ==> write_relation::<P>(old(state)", "ok ==> P::public_model(secret.view()).len()==32,\n        ok ==> write_relation::<P>(old(state)", 1),
        ("Some(i)=>i.session()==Session", "Some(i)=>i.ephemeral().len()==32 && i.session()==Session", 1),
        ("&& i.session()==self.session {1}", "&& i.session()==self.session && from_initiate(i) {1}", 1),
        ("assert(prior.accepts(message@));\n                    assert(c.transcript() =~= prior.transcript().push(message@));",
         "assert(prior.accepts(message@)); assert(client_split_witness(c,i,ck,h)); assert(client_split(c));\n                    assert(c.transcript() =~= prior.transcript().push(message@));", 1),
        ("Stage::NewResponder(r) => if self.endpoint",
         "Stage::NewResponder(r) => if initialized_responder(r) && self.endpoint", 1),
        ("read_relation::<P>(r.chaining(),r.transcript_hash(),r.private(),first@,ck1,h1)",
         ephemeral_width + " && read_relation::<P>(r.chaining(),r.transcript_hash(),r.private(),first@,ck1,h1)", 1),
        ("read_relation::<P>(r.chaining(),r.transcript_hash(),r.private(),message@,ck1,h1)",
         ephemeral_width + " && read_relation::<P>(r.chaining(),r.transcript_hash(),r.private(),message@,ck1,h1)", 1),
        ("assert(c.transcript().take(1) =~=", f"assert({origin}); assert(issued_split(c));\n                    assert(c.transcript().take(1) =~=", 1),
        ("&& c.send_counter()==0 && c.receive_counter()==0", f"&& {flags} && c.send_counter()==0 && c.receive_counter()==0", 2),
        ("type Transport=Channel<P>;", f"type Transport=Channel<P>;\n    open spec fn unused(c:Channel<P>)->bool {{ {flags} && (c.endpoint()!=Endpoint::Server || issued_split(c)) && (c.endpoint()!=Endpoint::Client || client_split(c)) }}", 1),
        ("Stage::PendingResponder(c,second) => if self.endpoint", "Stage::PendingResponder(c,second) => if Self::unused(c) && self.endpoint", 1),
        ("Stage::Established(c) => if c.session()", "Stage::Established(c) => if Self::unused(c) && c.session()", 1),
    ])

    gate_boundary(src)


OPERATIONS = HERE.parent / "padded-channel-operations/operations.rs"
CODEC = HERE.parent / "padded-record/codec.rs"
APPROVED = HERE.parent / "padded-approved-session/approved.rs"
RECEIPT = HERE.parent / "padded-delivery-receipt/receipt.rs"


def seal_counter(parent):
    amend(parent, [
        ("flight:Flight<I>,offset:usize}", "flight:Flight<I>,offset:usize,seals:Ghost<nat>}", 1),
        ("    pub closed spec fn route(", "    pub closed spec fn seals(&self)->nat{self.seals@}\n    pub closed spec fn route(", 1),
        ("ensures r.valid(),r.offset()==0,", "ensures r.seals()==channel.seal_calls()+1,r.valid(),r.offset()==0,", 1),
        ("        let f=source.begin_observable", "        let seals=Ghost(source.transport().seal_calls());\n        let f=source.begin_observable", 1),
        ("Self{route,flight:f,offset:0}", "Self{route,flight:f,offset:0,seals}", 1),
    ])


def gate_boundary(work):
    operations = work/"operations.rs"
    operations.write_text(OPERATIONS.read_text().replace("confined_boundary::","crate::"))
    (work/"request_codec.rs").write_text(CODEC.read_text().replace("use vstd::prelude::*;", "use alloc::vec::Vec;\nuse vstd::prelude::*;"))
    (work/"receipt.rs").write_text(RECEIPT.read_text().replace("confined_boundary::","crate::"))
    with (work/"lib.rs").open("a") as f:
        f.write("\npub mod operations; pub mod receipt;\n")
    approved = APPROVED.read_text().replace("confined_boundary::","crate::")
    post = "&&& final(wire).len()==self.approval().max_request+33"
    if approved.count(post)!=1:
        raise ValueError("changed approved request postcondition")
    approved = approved.replace(post,"""&&& final(wire)@==padded_packet::packet_frame(final(wire)@.skip(4))
                &&& padded_ops::codec::formatted(next.transport().sent()[0],m,self.approval().max_request,false)
                """ + post)
    pre = "ensures padded_ops::zero(final(original)@)"
    if approved.count(pre)!=1:
        raise ValueError("changed padded send contract")
    approved = approved.replace(pre,"""ensures
            body.len()<=self.approval().max_request && old(original).len()==self.approval().max_request+9 &&
            old(scratch).len()==self.approval().max_request+13 && old(wire).len()==self.approval().max_request+33 &&
            !self.transport().failed() && !self.transport().send_used() ==> next.is_some(),
            padded_ops::zero(final(original)@)""")
    with (work/"client.rs").open("a") as f:
        f.write("\n"+approved)

    amend(operations, [
        ('#[path="../padded-record/codec.rs"] mod codec;', '#[path="request_codec.rs"] pub mod codec;', 1),
        ("ensures zero(final(scratch)@),!ok", """ensures send_ready(*k,cap,record@,old(scratch).len() as nat,old(wire).len() as nat) &&
            !old(ch).failed() && !old(ch).send_used() ==> ok,
            zero(final(scratch)@),!ok""", 1),
        ("ensures zero(final(scratch)@),out.is_none()", """ensures
        final(ch).send_key()==old(ch).send_key(),final(ch).receive_key()==old(ch).receive_key(),
        final(ch).send_used()==old(ch).send_used(),out.is_some() ==> !final(ch).failed(),
        open_ready(*k,cap,wire@,old(scratch).len() as nat,old(dest).len() as nat) &&
            !old(ch).failed() && !old(ch).receive_used() &&
            P::open_model(old(ch).receive_key(),0,Seq::empty(),wire@.skip(4)).is_some()
            ==> final(ch).received()==old(ch).received().push(P::open_model(old(ch).receive_key(),0,Seq::empty(),wire@.skip(4)).unwrap()),
        zero(final(scratch)@),out.is_none()""", 1),
        ("    let decrypted=ch.open_once(cipher,scratch);",
         "    proof { ch.packet_operations(cipher@,Seq::empty()); }\n    let decrypted=ch.open_once(cipher,scratch);", 1),
    ])


def replay(work):
    prior = verify(work)
    rank = runpy.run_path(str(RANK))
    driver = rank["load"]("issued_boundary", rank["BOUNDARY_CHECK"])
    native = rank["load"]("issued_roster", rank["ROSTER_BUILD"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    flags = [verus, "--crate-type", "lib", "--edition=2021", "--num-threads", "3",
             "--rlimit", "100", "--triggers-mode", "silent"]
    src = work / "src"
    freshness(src)
    new = work / "issued"
    boundary = new / "boundary"
    boundary.mkdir(parents=True)
    count = driver.strict([*flags, "--crate-name", "confined_boundary", "--no-cheating", "--compile",
                           "--export", boundary / "confined_boundary.vir", "--out-dir", boundary,
                           src / "lib.rs"], new)
    roster, closure = native.exports(new, boundary, verus)
    target = work / "issued_receiver.rs"
    shutil.copy(HERE / target.name, target)
    keys = work / "issued_keys.rs"
    shutil.copy(HERE / keys.name, keys)
    shutil.copy(HERE/"request_gate.rs",work/"request_gate.rs")
    parent = work / "packet_response.rs"
    with parent.open("a") as f:
        f.write('\n#[path="issued_receiver.rs"] pub mod issued_receiver;\n')
    actor = work / "response_dispatch.rs"
    seal_counter(parent)
    args = [*flags, *native.import_flags(roster, boundary)]
    joined = driver.strict([*args, "--no-cheating", "--compile", actor], work)
    controls = []
    for label, method, old, wrong in (
        ("substitute responder receive key", "Offered::finish",
         "P::seal_model(c.send_key(),", "P::seal_model(c.receive_key(),"),
        ("repeat offer after handshake", "Offered::finish",
         "published: self.published,", "published: 0,"),
        ("withhold current packet from adaptive host", "drive",
         "host.deliver(n, payload);", "host.deliver(n, None);"),
        ("drop first application bytes in crossing packet", "Reserved::packet",
         "bytes.append(&mut application);", "application.clear(); bytes.append(&mut application);"),
    ):
        amend(target, [(old, wrong, 1)])
        try:
            code, log = driver.run([*args, "--verify-only-module", "pending_writer::packet_response::issued_receiver",
                                    "--verify-function", method, actor], work)
            if code != 1 or not any("error: " + failure in log for failure in
                                    ("postcondition not satisfied", "assertion failed", "invariant not satisfied")):
                raise ValueError(label + "\n" + log[-3000:])
        finally:
            shutil.copy(HERE / target.name, target)
        controls.append(label)
    label = "reverse both split keys in the Noise population"
    amend(keys, [("(c.receive_key(),c.send_key()) == roster::split_law::derive",
                  "(c.send_key(),c.receive_key()) == roster::split_law::derive", 1)])
    try:
        code, log = driver.run([*args, "--verify-only-module", "pending_writer::packet_response::issued_receiver::issued_keys",
                                "--verify-function", "derived", actor], work)
        if code != 1 or "error: postcondition not satisfied" not in log:
            raise ValueError(label + "\n" + log[-3000:])
    finally:
        shutil.copy(HERE / keys.name, keys)
    controls.append(label)
    gate = work/"request_gate.rs"
    for label, method, old, wrong in (
        ("accept request bytes on the service-to-parent route", "Waiting::receive",
         "if !same(route,peer) || !rw", "if !same(route,self.route) || !rw"),
        ("seal on a rejected request", "Waiting::decide",
         "if ok.is_none() {return Decision", "if false {return Decision"),
        ("release before delivering the second flight", "connect",
         "let reply=waiting.handshake_packet(route,true,52).unwrap();", "let reply=frame(copy(second.as_slice()));"),
    ):
        amend(gate, [(old,wrong,1)])
        try:
            code,log = driver.run([*args,"--verify-only-module","pending_writer::packet_response::issued_receiver::request_gate",
                                   "--verify-function",method,actor],work)
            if code != 1 or not any("error: "+s in log for s in
                                    ("postcondition not satisfied","precondition not satisfied","assertion failed")):
                raise ValueError(label + "\n" + log[-3000:])
        finally:
            shutil.copy(HERE/gate.name,gate)
        controls.append(label)
    frames = session.returns.frames((ARCHIVE / "public-frames.bin").read_bytes())
    offer = bytes.fromhex(frames[1]["wire_hex"])[4:]
    limits = [int.from_bytes(offer[i:i+4], "big") for i in (164, 168)]
    if limits != [16392, 61440]:
        raise ValueError("different issued limits")
    root = HERE.parents[1]
    sha = rank["sha"]
    return dict(boundary_verified=count, joined_verified=joined, roster_verified=closure["verified"],
                controls=controls, offered_limits=limits,
                toolchain=prior["toolchain"], flags=prior["flags"],
                inputs_sha256={**prior["inputs_sha256"], **{str(p.relative_to(root)):sha(p) for p in
                    (Path(__file__), SPLIT, AGREEMENT, INITIATOR, KEYS, OPERATIONS, CODEC, APPROVED, RECEIPT, HERE/"request_gate.rs", HERE / target.name, HERE / keys.name, ARCHIVE / "public-frames.bin")}},
                staged_sha256={**prior["staged_sha256"], **{p.name:sha(p) for p in
                    (target, keys, src/"operations.rs", work/"request_gate.rs", src/"request_codec.rs", src/"receipt.rs", src/"lib.rs", parent, src / "client.rs", src / "handshake.rs", src / "server.rs", src / "noise_nk.rs")}})


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(replay(Path(directory)), indent=2, sort_keys=True))
