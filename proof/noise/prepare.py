#!/usr/bin/env python3
"""Derive the one-shot, empty-payload NK model from pinned CryptoVerif 2.13.

The upstream file and its license are preserved under upstream/. This script
fails on every unexpected source change instead of silently editing a new model.
The generated model is an active, multi-session experiment for one approved
responder key and one adversary-chosen public prologue. Multi-epoch composition
and the attestation-to-prologue bridge are separate obligations.
"""
from pathlib import Path
import argparse

ROOT = Path(__file__).resolve().parent


def generate():
    text = (ROOT / "upstream/NK-PRFODH.cv").read_text()
    text = text.split("(* EXPECTED", 1)[0]
    def replace(old, new, count=1):
        nonlocal text
        if text.count(old) != count:
            raise ValueError(f"Expected {count} occurrences of {old!r}, found {text.count(old)}")
        text = text.replace(old, new)

    replace('  out_game "g1.ocv";', '')
    replace('  out_game "g2.ocv";', '')
    replace('  out_game "g3.ocv";', '')
    replace('  out_game "g4.ocv";', '')
    replace('  (* This is hash( hash("Noise_IK…") || "WireGuard v1 …" ), and it\'s *)\n  (* the same for all parties, so no need to calculate it with hash() *)',
        '  (* This is the 32-byte Noise_NK_25519_ChaChaPoly_SHA256 name: initial ck.\n'
        '     Only h mixes the public attestation prologue; ck is unchanged. *)')
    replace('channel c_start.', 'channel c_start.\nchannel c_public_prologue.\nchannel c_context_ready.')
    replace('fun counter_to_nonce(counter_t) : nonce_t [data].',
        'fun counter_to_nonce(counter_t) : nonce_t [data].\n'
        'equation counter_to_nonce(counter_0) = nonce_0.')
    replace('letfun prepare1(\n          key_hash: hashkey_t,',
        'letfun prepare1(\n          key_hash: hashkey_t, prologue: bitstring,')
    replace('letfun process1(\n          key_hash: hashkey_t,',
        'letfun process1(\n          key_hash: hashkey_t, prologue: bitstring,')
    replace('mix_hash_G(key_hash, hash_construction_identifier, S_X_pub_rcvd)',
        'mix_hash_G(key_hash, mix_hash_bitstring(key_hash, hash_construction_identifier, prologue), S_X_pub_rcvd)')
    replace('mix_hash_G(key_hash, hash_construction_identifier, S_r_pub)',
        'mix_hash_G(key_hash, mix_hash_bitstring(key_hash, hash_construction_identifier, prologue), S_r_pub)')
    replace('let initiator(key_hash: hashkey_t,', 'let initiator(key_hash: hashkey_t, prologue: bitstring,')
    replace('let responder(key_hash: hashkey_t,', 'let responder(key_hash: hashkey_t, prologue: bitstring,')
    replace('prepare1(key_hash, S_r_pub, payload1)', 'prepare1(key_hash, prologue, S_r_pub, payload1)')
    replace('        key_hash, S_r_priv, S_r_pub,', '        key_hash, prologue, S_r_priv, S_r_pub,')
    replace('in(c_config_initiator, payload1: bitstring);',
        'in(c_config_initiator, ());\n  let payload1 = empty_bitstring in')
    replace('in(c_init2resp_recv, (E_i_pub_rcvd: G_t, payload1_enc_rcvd: bitstring, payload2: bitstring));',
        'in(c_init2resp_recv, (E_i_pub_rcvd: G_t, payload1_enc_rcvd: bitstring));\n'
        '  let payload2 = empty_bitstring in')
    replace('      process1succ(H_r3, ck_r1, payload1_rcvd)',
        '      if payload1_rcvd = empty_bitstring then\n'
        '        process1succ(H_r3, ck_r1, payload1_rcvd)\n'
        '      else process1fail')
    replace('    process2succ(T_i_send, T_i_recv, H_i5, payload2_rcvd)',
        '    if payload2_rcvd = empty_bitstring then\n'
        '      process2succ(T_i_send, T_i_recv, H_i5, payload2_rcvd)\n'
        '    else process2fail')
    replace('if Zero(plaintext_0) = Zero(plaintext_1) then',
        'if counter = counter_0 && Zero(plaintext_0) = Zero(plaintext_1) then')
    replace('  get rcvd_counters(=side_index, =counter_rcvd) in processmsgfail else',
        '  if counter_rcvd <> counter_0 then processmsgfail else\n'
        '  get rcvd_counters(=side_index, =counter_rcvd) in processmsgfail else')
    replace('  out(c_publickeys, S_r_pub);',
        '  out(c_publickeys, (S_r_pub, key_hash));\n'
        '  (* The adversary chooses an arbitrary public context after seeing the\n'
        '     responder public key and hash-family key. Attestation fixes that\n'
        '     same context in reality. *)\n'
        '  in(c_public_prologue, prologue: bitstring);\n'
        '  out(c_context_ready, ());')
    replace('initiator(key_hash, S_r_pub, secret_bit)', 'initiator(key_hash, prologue, S_r_pub, secret_bit)')
    replace('responder(key_hash, S_r_priv, S_r_pub, secret_bit)',
        'responder(key_hash, prologue, S_r_priv, S_r_pub, secret_bit)')
    return ('(* Repository adaptation by the ZDR contributors, 2026-11-26.\n'
        '   Derived from CryptoVerif 2.13 examples/noiseNK/NK-PRFODH.cv.\n'
        '   Copyright/credit/license retained below and in upstream/LICENSE.\n'
        '   Scope and unresolved source-refinement obligations: README.md. *)\n\n' + text)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    path = ROOT / 'NK-zdr.cv'
    result = generate()
    if args.check:
        if not path.exists() or path.read_text() != result:
            raise SystemExit('Generated Noise model differs; run proof/noise/prepare.py and review it.')
    else:
        path.write_text(result)
