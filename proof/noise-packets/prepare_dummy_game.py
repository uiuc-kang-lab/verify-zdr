"""Length-only wire generation on the pinned replicated NK packet process."""

from prepare_packets import generate as packet_source


def generate():
    source = packet_source()

    def replace(old, new):
        nonlocal source
        if source.count(old) != 1:
            raise ValueError("changed dummy-game adaptation anchor: " + old)
        source = source.replace(old, new)

    replace("fun receipt_digest(bitstring): bitstring.", """fun receipt_digest(bitstring): bitstring.
(* The public dummy functions receive only the all-zero length string. Their
   sole equations are proved for the concrete encoders by Verus, for every input length. *)
fun dummy_request(bitstring):bitstring.
fun dummy_response(bitstring):bitstring.
equation forall bytes:bitstring; Zero(dummy_request(Zero(bytes))) = Zero(bytes).
equation forall bytes:bitstring; Zero(dummy_response(Zero(bytes))) = Zero(bytes).""")
    replace("in(c_public_prologue, prologue: bitstring);\n    out(c_context_ready, ());",
            """in(c_public_prologue, (prologue: bitstring, challenge: bitstring, offer: bitstring));
    out(c_context_ready, (packet_frame(challenge),packet_frame(offer)));""")
    for role, name, alt in [
        ("init", "plaintext_data_0", "plaintext_data_1"),
        ("resp", "plaintext_0", "plaintext_1"),
    ]:
        old_input = f"in(c_N_{role}_send_config, ({name}: bitstring, {alt}: bitstring, counter: counter_t));"
        dummy = "dummy_request" if role == "init" else "dummy_response"
        replace(old_input, f"""in(c_N_{role}_send_config, ({name}: bitstring, use_original:bool, counter: counter_t));
      let {alt} = if_fun(use_original, {name}, {dummy}(Zero({name}))) in""")
    return source
