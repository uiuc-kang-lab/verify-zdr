"""Add public serialization and authenticated receipt observation to the pinned NK game."""
from pathlib import Path
import sys

NOISE = Path(__file__).resolve().parents[1] / 'noise'
sys.path.insert(0, str(NOISE))
from prepare_contexts import generate as contexts


def generate():
    source = contexts()
    if source != (NOISE / 'NK-contexts.cv').read_text():
        raise ValueError('Regenerated multi-context NK game differs from its checked source')

    def replace(old, new):
        nonlocal source
        if source.count(old) != 1:
            raise ValueError(f'Expected one source occurrence of {old!r}')
        source = source.replace(old, new)

    replace('channel c_publickeys.', '''channel c_publickeys.
channel c_client_receipt.
(* Public deterministic algorithms. The game assumes no injectivity or
   cryptographic property of these wire encoders or of the receipt digest. *)
fun packet_join(bitstring,bitstring): bitstring.
fun packet_frame(bitstring): bitstring.
fun receipt_digest(bitstring): bitstring.''')
    for key, tag, channel, state in [
            ('E_i_pub_sent', 'payload1_enc', 'c_init2resp_send', ''),
            ('E_r_pub_sent', 'payload2_enc', 'c_resp2init_send', ', Ok'),
            ('E_r_pub_sent', 'payload2_enc', 'c_resp2init_send', ', Leak(T_r_recv, T_r_send)')]:
        args = f'{key}, {tag}{state}'
        wire = f'packet_frame(packet_join(G_to_bitstring({key}), {tag}))'
        replace(f'out({channel}, ({args}))', f'out({channel}, ({args}, {wire}))')
    for channel in ('c_N_init_send', 'c_N_resp_send'):
        replace(f'out({channel}, (counter, ciphertext_data_send))',
                f'out({channel}, (counter, ciphertext_data_send, packet_frame(ciphertext_data_send)))')
    event = ('event rcvd_msg_initiator(G_t, bitstring, G_t, bitstring, bitstring, \n'
             '''                      G_t, bitstring, bitstring, key_t, key_t,
                      counter_t, bitstring, bitstring).''')
    replace(event, event + '\n' + event.replace('rcvd_msg_initiator', 'issued_receipt').replace('bitstring).', 'bitstring, bitstring).'))
    args = 'S_r_context, prologue_context, E_i_pub, payload1, payload1_enc, E_r_pub, payload2, payload2_enc, T_r_recv, T_r_send, counter, ciphertext, plaintext'
    query = f'''query
  S_r_context:G_t, prologue_context:bitstring, E_i_pub:G_t, payload1:bitstring, payload1_enc:bitstring,
  E_r_pub:G_t, payload2:bitstring, payload2_enc:bitstring, T_r_recv:key_t, T_r_send:key_t,
  counter:counter_t, ciphertext:bitstring, plaintext:bitstring, observed:bitstring;
  inj-event(issued_receipt({args}, observed)) ==>
    inj-event(sent_msg_responder({args})) && observed = packet_frame(receipt_digest(ciphertext)).'''
    replace('(* Secrecy *)', query + '\n\n(* Secrecy *)')
    fields = 'S_r_pub, prologue, E_i_pub_sent, payload1, payload1_enc, E_r_pub_rcvd, payload2_rcvd, payload2_enc_rcvd, T_i_send, T_i_recv, counter_rcvd, ciphertext_data_rcvd, plaintext_data_rcvd'
    received = f'event rcvd_msg_initiator({fields})'
    replace(received, received + f''';
      let wire_receipt = packet_frame(receipt_digest(ciphertext_data_rcvd)) in
      event issued_receipt({fields}, wire_receipt);
      out(c_client_receipt, wire_receipt)''')
    return source
