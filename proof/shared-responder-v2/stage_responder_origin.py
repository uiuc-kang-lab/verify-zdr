"""Record the concrete responder's two DH operands only in the verification build."""
from pathlib import Path

from stage_issued_keys import once
from stage_retained_wire import section

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "responder_origin.rs"
CRATE = "responder_origin"
DEPS = ("confined_boundary", "query_driver", "wire_origin", "issued_inputs", "application_frame", "issued_outputs")
WRITE = HERE / "external_service_write.rs.in"
HELPERS = (HERE / "external_write_return.rs", HERE / "external_round.rs")
INPUTS = (Path(__file__), SOURCE, WRITE, *HELPERS)


def stamp(noise):
    src = noise.read_text()
    guard = "#[cfg(verus_keep_ghost)] "
    src = once(src, "    p:P, keys:Keys<P::Secret>, sent:bool,", "    " + guard +
               "coins:Ghost<Option<(Seq<u8>,Seq<u8>)>>,\n    p:P, keys:Keys<P::Secret>, sent:bool,")
    src = once(src, "    pub closed spec fn send_key(&self)",
               "    pub closed spec fn responder_coins(&self)->Option<(Seq<u8>,Seq<u8>)>{self.coins@}\n"
               "    pub closed spec fn send_key(&self)")
    src = section(src, "fn channel<P:", "pub struct Initiator", [
        ("second:[u8;48])->", "second:[u8;48]," + guard + "coins:Ghost<Option<(Seq<u8>,Seq<u8>)>>)->"),
        ("    ensures c.send_key()", "    ensures c.responder_coins()==coins@, c.send_key()"),
        ("    Channel {p,keys,", "    Channel {" + guard + "coins,p,keys,"),
    ])
    src = once(src, "    let c=channel(i.p,", "    " + guard + "let operands=Ghost(None);\n    let c=channel(i.p,")
    src = once(src, "Endpoint::Client,i.first,packet)", "Endpoint::Client,i.first,packet," + guard + "operands)")
    src = once(src, "    let keys=split(&mut r.p,r.state,false);", "    " + guard +
               "let operands=Ghost(Some((r.private(),ephemeral.view())));\n    let keys=split(&mut r.p,r.state,false);")
    src = once(src, "Endpoint::Server,packet,*second)", "Endpoint::Server,packet,*second," + guard + "operands)")
    src = section(src, "pub fn write_handshake", "pub open spec fn read_relation", [
        ("        ok ==> write_relation", "        ok ==> P::public_model(secret.view()).len()==32,\n        ok ==> write_relation"),
    ])
    src = section(src, "pub fn split<P:", "pub struct Channel", [
        ("    ensures keys.sending()==", "    ensures keys.sending().len()==32,keys.receiving().len()==32,\n        keys.sending()=="),
    ])
    src = section(src, "pub fn finish_responder", "pub open spec fn initialized_responder", [
        ("ephemeral.len()==32 && read_relation", "c.responder_coins()==Some((r.private(),ephemeral))"
         " && P::public_model(ephemeral).len()==32 && c.send_key().len()==32 && c.receive_key().len()==32"
         " && ephemeral.len()==32 && read_relation"),
    ])
    src = section(src, "Stage::NewResponder(r)=>{", "self.state=Stage::PendingResponder(c,second)", [
        ("ephemeral.len()==32 && read_relation", "c.responder_coins()==Some((r.private(),ephemeral))"
         " && P::public_model(ephemeral).len()==32 && c.send_key().len()==32 && c.receive_key().len()==32"
         " && ephemeral.len()==32 && read_relation"),
    ])
    src = once(src, "    &&& c.endpoint()==Endpoint::Server && c.transcript().len()==2 && ephemeral.len()==32",
               "    &&& c.responder_coins()==Some((s,ephemeral))\n"
               "    &&& P::public_model(ephemeral).len()==32 && c.receive_key().len()==32 && c.send_key().len()==32\n"
               "    &&& c.endpoint()==Endpoint::Server && c.transcript().len()==2 && ephemeral.len()==32")
    noise.write_text(src)


def attach(work, entries):
    stamp(entries["confined_boundary"][0].with_name("noise_nk.rs"))
    delivery = entries["issued_outputs"][0].with_name("deferred_delivery.rs")
    anchor = "    pub fn publish<I:Recorded>"
    delivery.write_text(once(delivery.read_text(), anchor, WRITE.read_text() + "\n" + anchor))
    folder = work / CRATE
    folder.mkdir()
    source = folder / SOURCE.name
    source.write_bytes(SOURCE.read_bytes())
    for helper in HELPERS:
        (folder / helper.name).write_bytes(helper.read_bytes())
    entries[CRATE] = source, DEPS


CONTROLS = (
    ("charge_an_incomplete_second_write_as_complete", CRATE, "external_round.rs", "external_round", "exchange",
     "bytes,w.flight(),48,have)", "bytes,w.flight(),48,true)"),
    ("mask_failed_service_flush", CRATE, "external_write_return.rs", "external_write_return", "paired",
     "slot.progress(ctx,Action::Returned(flush_ok));", "slot.progress(ctx,Action::Returned(true));"),
    ("lose_prefix_on_refused_second_write", CRATE, "external_write_return.rs", "external_write_return", "put",
     "Action::Bytes(n)", "Action::Bytes(if ok {n} else {0})"),
    ("restart_recorded_offset_at_zero", CRATE, "external_write_return.rs", "external_write_return", "Trace::write_all",
     "self.io.emitted().len()-before", "self.io.emitted().len()"),
    ("check_other_receipt_address", "issued_outputs", "opaque_service_comparison.rs", "opaque_service_comparison", "accept",
     "right.accept(ctx,y)", "right.accept(0,y)"),
    ("substitute_static_operand_at_ephemeral_dh", CRATE, SOURCE.name, None, "issued",
     "let ee=K::dh_model(ephemeral,peer);", "let ee=K::dh_model(stat,peer);"),
    ("exchange_source_coin_origins", "confined_boundary", "noise_nk.rs", "noise_nk", "finish_responder",
     "Ghost(Some((r.private(),ephemeral.view())))", "Ghost(Some((ephemeral.view(),r.private())))"),
    ("normalize_external_split_backwards", CRATE, SOURCE.name, None, "projection",
     "middle::encoding(status)==seq![1u8]+q.receive+q.send", "middle::encoding(status)==seq![1u8]+q.send+q.receive"),
)
