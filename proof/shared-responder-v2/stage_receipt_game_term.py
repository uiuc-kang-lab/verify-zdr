"""Extract the original receipt branch and append its checked byte interpretation."""
import os
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = (HERE.parents[1] if (HERE / "issued_game.py").is_file()
        else Path(os.environ.get("ZDR_ROOT", Path.cwd())).resolve())
PROOF = ROOT / "proof/shared-responder-v2"
sys.path.insert(0, str(PROOF / "issued_terms"))
sys.path.insert(0, str(PROOF))
import reify
import check_issued_terms as terms

BODIES = 4
INPUTS = (Path(__file__), HERE / "receipt_game_term.rs.in", HERE / "check_receipt_game_term.py",
          HERE / "receipt-game-term-evidence.json", Path(reify.__file__), Path(terms.__file__),
          PROOF / "check_issued_membership.py", PROOF / "issued_game.py", PROOF / "issued-membership-evidence.json")

HELPER = """letfun process_msg(side_index:bitstring,counter_rcvd:counter_t,ciphertext_rcvd:bitstring,T_i_recv:key_t)=
if $counter <> counter_0 then processmsgfail else
get rcvd_counters(=side_index,=counter_rcvd) in processmsgfail else
insert rcvd_counters(side_index,counter_rcvd);
let injbot(plaintext)=$open in (processmsgsucc(plaintext)) else (processmsgfail)."""

FLIGHT = """let initiator(context<=n_C,key_hash:hashkey_t,prologue:bitstring,S_r_pub:G_t,secret_bit_I:bool)=
! i_N_init_parties<=n_S in(c_config_initiator,());let payload1=empty_bitstring in
let prepare1succ(E_i_priv:Z_t,E_i_pub_sent:G_t,payload1_enc:bitstring,H_i3:hashoutput_t,ck_i1:hashoutput_t)=prepare1(key_hash,prologue,S_r_pub,payload1) in
out(c_init2resp_send,(E_i_pub_sent,payload1_enc,packet_frame(packet_join(G_to_bitstring(E_i_pub_sent),payload1_enc))));
in(c_resp2init_recv,(E_r_pub_rcvd:G_t,payload2_enc_rcvd:bitstring));
let honest_session_i=true in
let process2succ(T_i_send:key_t,T_i_recv:key_t,H_i5:hashoutput_t,payload2_rcvd:bitstring)=process2(key_hash,E_i_priv,E_i_pub_sent,E_r_pub_rcvd,payload2_enc_rcvd,H_i3,ck_i1) in
if not(honest_session_i) then out(c_wait_before_2nd_part,Leak(T_i_send,T_i_recv)) else out(c_wait_before_2nd_part,Ok);
(( !i_Nis<=n_M in(c_N_init_send_config,(plaintext_data_0:bitstring,use_original:bool,counter:counter_t));
let plaintext_data_1=if_fun(use_original,plaintext_data_0,dummy_request(Zero(plaintext_data_0))) in
let preparemsgsucc(ciphertext_data_send:bitstring,plaintext_data_send:bitstring)=prepare_msg((context,is_initiator,i_N_init_parties),secret_bit_I,plaintext_data_0,plaintext_data_1,counter,T_i_send) in
event sent_msg_initiator(S_r_pub,prologue,E_i_pub_sent,payload1,payload1_enc,E_r_pub_rcvd,payload2_rcvd,payload2_enc_rcvd,T_i_send,T_i_recv,counter,ciphertext_data_send,plaintext_data_send);
out(c_N_init_send,(counter,ciphertext_data_send,packet_frame(ciphertext_data_send))) )|(
!i_Nir<=n_M in(c_N_init_recv,(counter_rcvd:counter_t,ciphertext_data_rcvd:bitstring));
let processmsgsucc(plaintext_data_rcvd:bitstring)=process_msg((context,is_initiator,i_N_init_parties),$arg_count,$arg_cipher,$arg_key) in
event rcvd_msg_initiator(S_r_pub,prologue,E_i_pub_sent,payload1,payload1_enc,E_r_pub_rcvd,payload2_rcvd,payload2_enc_rcvd,T_i_send,T_i_recv,counter_rcvd,ciphertext_data_rcvd,plaintext_data_rcvd);
let wire_receipt=$output in
event issued_receipt(S_r_pub,prologue,E_i_pub_sent,payload1,payload1_enc,E_r_pub_rcvd,payload2_rcvd,payload2_enc_rcvd,T_i_send,T_i_recv,counter_rcvd,ciphertext_data_rcvd,plaintext_data_rcvd,wire_receipt);
out(c_client_receipt,$send) ))."""

DECLS = ("table rcvd_counters(bitstring,counter_t).", "const is_initiator:side.",
         "fun receipt_digest(bitstring):bitstring.", "fun packet_frame(bitstring):bitstring.",
         "equation counter_to_nonce(counter_0)=nonce_0.", "const counter_0:counter_t.",
         "expand AEAD_nonce(key_t,bitstring,bitstring,bitstring,nonce_t,enc,dec,injbot,Zero,P_enc,P_encctxt).",
         "let concat_two_keys(T_i_send:key_t,T_i_recv:key_t)=HKDF2(ck_i2,empty_val) in process2succ(T_i_send,T_i_recv,H_i5,payload2_rcvd)",
         "(!i_C<=n_C in(c_new_context,(previous:v2_cursor_t,challenge:bitstring));",
         "(initiator(i_C,key_hash,prologue,S_r_pub,secret_bit)|responder(i_C,key_hash,prologue,S_r_priv,S_r_pub,secret_bit))")


def render(tree, names):
    name, children = tree
    if not children:
        if name not in names:
            raise ValueError("out-of-scope receipt variable " + name)
        return names[name]
    args = [render(child, names) for child in children]
    if name == "dec":
        cipher, ad, key, nonce = args
        return f"K::open_model({key},{nonce},{ad},{cipher})"
    if name == "counter_to_nonce":
        (counter,) = args
        # This occurrence is reached under counter==counter_0; its byte interpretation maps zero to nonce zero.
        return counter
    if name in ("receipt_digest", "packet_frame"):
        (arg,) = args
        op = {"receipt_digest": "digest", "packet_frame": "frame"}[name]
        return f"{op}({arg})"
    raise ValueError("unknown receipt operation " + name)


def generated(game):
    ts = reify.tokens(game)
    for decl in DECLS:
        reify.one(ts, decl)
    h = reify.match(ts, "letfun process_msg(", HELPER)
    f = reify.match(ts, "let initiator(", FLIGHT)
    args = {"counter_rcvd": "counter", "ciphertext_data_rcvd": "cipher", "T_i_recv": "key"}
    scope = {formal: render(f[actual], args) for formal, actual in
             (("counter_rcvd", "arg_count"), ("ciphertext_rcvd", "arg_cipher"), ("T_i_recv", "arg_key"))}
    scope["empty_bitstring"] = "Seq::empty()"
    values = {"counter": render(h["counter"], scope), "open": render(h["open"], scope),
              "wire": render(f["send"], {"wire_receipt": render(f["output"], args)})}
    template = (HERE / "receipt_game_term.rs.in").read_text()
    for slot, value in values.items():
        anchor = f"@{slot}@"
        if template.count(anchor) != 1:
            raise ValueError("ambiguous receipt-term template " + anchor)
        template = template.replace(anchor, value)
    return template


def attach(root):
    import check_receipt_game_term as checker
    source = checker.verify_evidence()
    mod = root.with_name("issued_receipt_term.rs")
    if mod.exists() or "pub mod issued_receipt_term;" in root.read_text():
        raise ValueError("issued receipt module already attached")
    mod.write_text(source)
    with root.open("a") as fp:
        fp.write("\npub mod issued_receipt_term;\n")
