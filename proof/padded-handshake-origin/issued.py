"""Relate accepted NK handshakes to the stateful issued V2 constructor."""
import json
from pathlib import Path
import runpy
import sys
import tempfile
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "shared-responder-v2"))
import check_issued_game as issued

handshake = SimpleNamespace(**runpy.run_path(str(HERE / "check.py")))

BASE = "f56409a051cd3c340b21a9a8367d1ea10be415017368141ce264af87538be513"
READY_ARGS = "epoch, parent, slot, challenge, offer, pk, binding"
KEY_ARGS = "epoch, " + handshake.FIELDS
QUERY = (f"inj-event(accepted_issued(epoch, parent, slot, challenge, offer, {handshake.FIELDS})) ==> "
         f"(inj-event(prepared_issued({KEY_ARGS})) && inj-event(issued_context({READY_ARGS})))")


def generate():
    source = issued.generate()
    if issued.digest(source) != BASE:
        raise ValueError("wrong V2 computational constructor")
    once = issued.once
    types = ", ".join(handshake.TYPES)
    fields = ", ".join(f"{f}: {t}" for f, t in zip(handshake.FIELDS.split(", "), handshake.TYPES))
    declarations = f"""event accepted_issued(n_C, v2_cursor_t, v2_cursor_t, bitstring, bitstring, {types}).
event prepared_issued(n_C, {types}).
event issued_context(n_C, v2_cursor_t, v2_cursor_t, bitstring, bitstring, G_t, bitstring).
query epoch <= n_C, parent: v2_cursor_t, slot: v2_cursor_t, challenge: bitstring, offer: bitstring, {fields};
    {QUERY}.

"""
    source = once(source, "let initiator(context<=n_C,", declarations + "let initiator(context<=n_C, "
                  "previous_slot:v2_cursor_t, current_slot:v2_cursor_t, input_challenge:bitstring, published_offer:bitstring,")
    source = once(source, "initiator(i_C,key_hash,", "initiator(i_C,previous,cursor,challenge,offer,key_hash,")
    public = "      out(c_context_ready,(cursor,v2_ready(packet_frame(challenge),packet_frame(offer))));"
    source = once(source, public, "      event issued_context(i_C,previous,cursor,challenge,offer,S_r_pub,prologue);\n"+public)
    verdict = "    out(c_wait_before_2nd_part, Ok);"
    args = handshake.INIT.replace("context,", "context, previous_slot, current_slot, input_challenge, published_offer,", 1)
    source = once(source, verdict, f"    event accepted_issued({args});\n" + verdict)
    send = "        out(c_resp2init_send, (E_r_pub_sent, payload2_enc, Ok,"
    model = once(source, send, f"        event prepared_issued({handshake.RESP});\n" + send)
    erased = once(model, declarations, "")
    for line in model.splitlines(keepends=True):
        if line.lstrip().startswith(("event accepted_issued(", "event issued_context(", "event prepared_issued(")) and line.rstrip().endswith(";"):
            erased = once(erased, line, "")
    erased = once(erased, " previous_slot:v2_cursor_t, current_slot:v2_cursor_t, input_challenge:bitstring, published_offer:bitstring,", "")
    erased = once(erased, "initiator(i_C,previous,cursor,challenge,offer,", "initiator(i_C,")
    if issued.digest(erased) != BASE:
        raise ValueError("removing the proof observations did not recover the issued game")
    return model


def check(work):
    prior = json.loads((issued.HERE / "issued-game-evidence.json").read_text())
    if (issued.noise.digest(issued.noise.TOOL) != prior["tool_sha256"]
            or issued.noise.digest(issued.noise.LIBRARY) != prior["library_sha256"]):
        raise ValueError("wrong verifier or assumptions library for the issued game")
    source = generate()
    result = issued.run(work, "issued-origin", source)
    targets = dict(issued.packet.TARGETS, issued_origin=QUERY)
    queries = issued.noise.require_complete(result, targets)
    return {"query":QUERY, "queries_proved":sorted(queries), "game_sha256":issued.digest(source),
            "parent_sha256":BASE, "tool_sha256":issued.noise.digest(issued.noise.TOOL),
            "library_sha256":issued.noise.digest(issued.noise.LIBRARY),
            "issued_origin":queries["issued_origin"],
            "time_aliases":dict(sorted(issued.time_aliases(result, {"origin":queries["issued_origin"]}).items()))}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(check(Path(work)), indent=2))
