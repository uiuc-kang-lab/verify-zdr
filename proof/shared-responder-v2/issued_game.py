"""Construct the V2 issued-key game from the selected length-dummy NK game."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
PACKETS = HERE.parent / "noise-packets"
sys.path.insert(0, str(PACKETS))
from prepare_dummy_game import generate as packet_game


def once(source, before, after):
    if source.count(before) != 1:
        raise ValueError("unexpected game site: " + before)
    return source.replace(before, after)


def generate():
    base = packet_game()
    declarations = (HERE / "issued_setup.cv.in").read_text()
    process = (HERE / "issued_process.cv.in").read_text()
    prefix, original = base.split("\nprocess\n")
    if "new S_r_priv: Z_t;" not in original or "out(c_publickeys, S_r_pub);" not in original:
        raise ValueError("different packet context constructor")
    source = once(prefix, "let initiator(", declarations + "\nlet initiator(")
    first = "in(c_init2resp_recv, (E_i_pub_rcvd: G_t, payload1_enc_rcvd: bitstring));"
    source = once(source, first, first + """
  get v2_peer_used(=(context,is_responder)) in yield else
  insert v2_peer_used((context,is_responder));""")
    # The table expansion specializes the NK roles for the initial and the
    # successor state. Apply the ODH equivalence to each resulting key pair.
    source = once(source,
                  "crypto prf_odh(HKDF8) [variables: E_i_priv_2 -> a, S_r_priv_2 -> b .];",
                  "crypto prf_odh(HKDF8) [variables: E_i_priv_4 -> a, S_r_priv_3 -> b .];\n"
                  " crypto prf_odh(HKDF8) [variables: E_i_priv_5 -> a, S_r_priv_4 -> b .];")
    return source + "\n" + process


if __name__ == "__main__":
    sys.stdout.write(generate())
