#!/usr/bin/env python3
"""Prove the public context origin of both Noise roles in the selected packet game."""
import hashlib
import json
from pathlib import Path
import re
import tempfile

import check_executable_observer as base
import query_resources as resources

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RISK = HERE / 'packet_advantage_bound_evidence.json'
RISK_PIN = '6b051f9173000e6a8e2baba35617d8eac1ab6ab0c89763d7741ddf399695b981'
PACKET = resources.RECEIPT
LABEL = '(context,is_initiator)'
ATTEMPT = '(context,i_N_init_parties,is_initiator)'
BOOT_LABEL = '(i_C,is_initiator)'
FIELDS = 'S_r_pub,prologue,challenge_ctx,offer_ctx'
BOOT_FIELDS = 'S_r_pub,prologue,challenge,offer,packet_frame(challenge),packet_frame(offer)'
DECLARATIONS = """event key_announced(bitstring,G_t).
event setup_registered(bitstring,G_t,bitstring,bitstring,bitstring,bitstring,bitstring).
event first_sent(bitstring,bitstring,G_t,bitstring,bitstring,bitstring).
event responder_opened(bitstring,G_t,bitstring,bitstring,bitstring,G_t).
event receipt_reached(bitstring,bitstring,G_t,bitstring,bitstring,bitstring).
"""
QARGS = 'ctx:bitstring,pk:G_t,pr:bitstring,ch:bitstring,ofr:bitstring'
VARS = 'ctx,pk,pr,ch,ofr'
REGISTERED = f'event(setup_registered({VARS},packet_frame(ch),packet_frame(ofr)))'
QUERIES = {
    'advertisement': f'query {QARGS},fc:bitstring,fo:bitstring; inj-event(setup_registered({VARS},fc,fo)) ==> inj-event(key_announced(ctx,pk)) && fc = packet_frame(ch) && fo = packet_frame(ofr).',
    'initiator': f'query {QARGS},session:bitstring; event(first_sent(session,{VARS})) ==> {REGISTERED}.',
    'responder': f'query {QARGS},actual:G_t; event(responder_opened({VARS},actual)) ==> {REGISTERED} && actual = pk.',
    'receipt': f'query {QARGS},session:bitstring; event(receipt_reached(session,{VARS})) ==> event(first_sent(session,{VARS})).',
}
SCRIPT = 'set autoExpand = false.\nproof { allowed_collisions; expand; simplify; success }'
CTX_KEY = 'out(c_publickeys, S_r_pub);'
READY = 'out(c_context_ready, (packet_frame(challenge),packet_frame(offer)));'
FIRST = 'out(c_init2resp_send, (E_i_pub_sent'
# This point is in the success branch of process1, before preparation of flight 2.
OPENED = 'let prepare2succ(E_r_priv: Z_t, E_r_pub_sent: G_t'
RECEIPT = 'out(c_client_receipt, wire_receipt)'


def instrument(source):
    """Record every edit so removal of instrumentation reconstructs every source byte."""
    edits = []

    def change(old, new):
        nonlocal source
        if source.count(old) != 1:
            raise ValueError('changed packet instrumentation site: ' + old)
        source = source.replace(old, new)
        edits.append((new, old))

    # Select the structural questions on a copy. Secrecy has a separate proof.
    originals = re.findall(r'(?ms)^query\b.*?\.', source)
    if len(originals) != 4:
        raise ValueError('different original query set')
    for query, (name, replacement) in zip(originals, QUERIES.items()):
        change(query, f'(* scope {name} *)\n{replacement}')
    old_script, = re.findall(r'(?s)\bproof\s*\{.*?\}', source)
    change(old_script, SCRIPT)
    change('let initiator(', DECLARATIONS + '\nlet initiator(')
    for role in ('initiator', 'responder'):
        sig = f'let {role}(context<=n_C, key_hash: hashkey_t,'
        change(sig, sig + ' challenge_ctx:bitstring, offer_ctx:bitstring,')
        call = f'{role}(i_C,key_hash, prologue,'
        change(call, f'{role}(i_C,key_hash,challenge,offer, prologue,')
    change(CTX_KEY, f'event key_announced({BOOT_LABEL},S_r_pub);\n    ' + CTX_KEY)
    change(READY, f'event setup_registered({BOOT_LABEL},{BOOT_FIELDS});\n    ' + READY)
    for site, name in ((FIRST, 'first_sent'), (OPENED, 'responder_opened'), (RECEIPT, 'receipt_reached')):
        fields = FIELDS + (',exp(g,S_r_priv)' if site == OPENED else '')
        label = LABEL if site == OPENED else ATTEMPT + ',' + LABEL
        change(site, f'event {name}({label},{fields});\n    ' + site)
    return source, edits


def erased(source, edits):
    for added, original in reversed(edits):
        if source.count(added) != 1:
            raise ValueError('changed monitored expression: '+added)
        source = source.replace(added, original)
    return source


def unique_replace(source, before, after):
    if source.count(before) != 1:
        raise ValueError('expected one occurrence of '+before)
    return source.replace(before, after)


# CryptoVerif prints quantifiers in its own order. Compare the complete
# statements, including injectivity, equality, and the absence of a loss term.
PARAMS = 'ofr, ch, pr, ctx'
PARAMS_SESSION = PARAMS + ', session: bitstring, pk: G_t'
REGISTER_ARGS = 'ctx, pk, pr, ch, ofr, packet_frame(ch), packet_frame(ofr)'
ROLE_ARGS = 'session, ctx, pk, pr, ch, ofr'
CHECKED = {
    'advertisement': 'forall fo, fc, ' + PARAMS + ': bitstring, pk: G_t; '
        'inj-event(setup_registered(ctx, pk, pr, ch, ofr, fc, fo)) ==> '
        '(inj-event(key_announced(ctx, pk)) && (fc = packet_frame(ch)) && (fo = packet_frame(ofr)))',
    'initiator': f'forall {PARAMS_SESSION}; event(first_sent({ROLE_ARGS})) ==> event(setup_registered({REGISTER_ARGS}))',
    'responder': f'forall actual, pk: G_t, {PARAMS}: bitstring; '
        f'event(responder_opened(ctx, pk, pr, ch, ofr, actual)) ==> (event(setup_registered({REGISTER_ARGS})) && (actual = pk))',
    'receipt': f'forall {PARAMS_SESSION}; event(receipt_reached({ROLE_ARGS})) ==> event(first_sent({ROLE_ARGS}))',
}


def classified(output):
    yes = re.findall(r'^RESULT Proved (.+)$', output, re.M)
    failures = re.findall(r'^RESULT Could not prove (.+)\.$', output, re.M)
    no = [query for line in failures for query in re.split(r'; (?=forall )', line)]
    if (sorted(yes + no) != sorted(CHECKED.values())
            or ('All queries proved.' in output) != (not no)):
        raise ValueError('unexpected result, probability bound, or query set: '+str(yes + no))
    return sorted(name for name, statement in CHECKED.items() if statement in no)


def run_model(tool, library, folder, title, source, expected_failures):
    path = folder / (title+'.cv')
    path.write_text(source)
    _, output = base.capture([tool, '-lib', library.with_suffix(''), path], folder)
    if classified(output) != sorted(expected_failures):
        raise ValueError('unexpected exact structural results for '+title)
    return {'model_sha256': base.sha(path), 'unproved': sorted(expected_failures)}


# These controls change only proof events. The network, inputs, keys, and
# executable cryptographic operations of the packet process stay identical.
CONTROLS = {
    'mislabel_announced_context': (
        f'event key_announced({BOOT_LABEL},S_r_pub);',
        'event key_announced((i_C,is_responder),S_r_pub);', ['advertisement']),
    'swap_recorded_frames': (
        f'event setup_registered({BOOT_LABEL},{BOOT_FIELDS});',
        f'event setup_registered({BOOT_LABEL},S_r_pub,prologue,challenge,offer,packet_frame(offer),packet_frame(challenge));',
        ['advertisement', 'initiator', 'responder']),
    'record_peer_key_as_responder': (
        f'event responder_opened({LABEL},{FIELDS},exp(g,S_r_priv));',
        f'event responder_opened({LABEL},{FIELDS},E_i_pub_rcvd);', ['responder']),
    'mislabel_receipt_attempt': (
        f'event receipt_reached({ATTEMPT},{LABEL},{FIELDS});',
        f'event receipt_reached((context,i_N_init_parties,is_responder),{LABEL},{FIELDS});', ['receipt']),
    'record_challenge_as_offer': (
        f'event first_sent({ATTEMPT},{LABEL},{FIELDS});',
        f'event first_sent({ATTEMPT},{LABEL},S_r_pub,prologue,challenge_ctx,challenge_ctx);', ['initiator', 'receipt']),
}


def actual_operations(source):
    # Check the operands at the cryptographic calls and the channel outputs
    # that the instrumentation observes. Each anchor belongs to the pinned game.
    compact = ' '.join(source.split())
    anchors = [
        'new S_r_priv: Z_t; let S_r_pub = exp(g, S_r_priv) in out(c_publickeys, S_r_pub); '
        'in(c_public_prologue, (prologue: bitstring, challenge: bitstring, offer: bitstring)); '
        'out(c_context_ready, (packet_frame(challenge),packet_frame(offer)));',
        'prepare1(key_hash, prologue, S_r_pub, payload1) in out(c_init2resp_send,',
        'mix_hash_G(key_hash, mix_hash_bitstring(key_hash, hash_construction_identifier, prologue), S_X_pub_rcvd)',
        'let es_i: G_t = DH(S_X_pub_rcvd, E_i_priv) in',
        'process1( key_hash, prologue, S_r_priv, S_r_pub, E_i_pub_rcvd, payload1_enc_rcvd) in let prepare2succ(',
        'mix_hash_G(key_hash, mix_hash_bitstring(key_hash, hash_construction_identifier, prologue), S_r_pub)',
        'let es_r: G_t = DH(E_i_pub_rcvd, S_r_priv) in',
        'let wire_receipt = packet_frame(receipt_digest(ciphertext_data_rcvd)) in',
    ]
    for anchor in anchors:
        if compact.count(anchor) != 1:
            raise ValueError('changed context cryptographic or wire operation: '+anchor)


def check():
    packet = resources.underlying()
    if base.sha(RISK) != RISK_PIN:
        raise ValueError('changed packet probability receipt')
    prior = json.loads(RISK.read_bytes())
    if prior['packet']['game_sha256'] != packet['game_sha256']:
        raise ValueError('different selected packet game')
    cv = ROOT / '.tools/formal/cryptoverif2.13'
    tool, library = cv/'cryptoverif', cv/'examples/noiseNK/mylib.cvl'
    if base.sha(tool) != packet['tool_sha256'] or base.sha(library) != packet['library_sha256']:
        raise ValueError('different packet verifier or library')
    original = resources.generate()
    actual_operations(original)
    monitored, edits = instrument(original)
    if erased(monitored, edits) != original:
        raise ValueError('monitored process does not erase to selected packet game')
    with tempfile.TemporaryDirectory(prefix='zdr-context-origin-') as folder:
        folder = Path(folder)
        positive = run_model(tool, library, folder, 'selected', monitored, [])
        controls = {}
        for name, (before, after, missing) in CONTROLS.items():
            changed = unique_replace(monitored, before, after)
            if erased(unique_replace(changed, after, before), edits) != original:
                raise ValueError('control changed the packet process: '+name)
            controls[name] = run_model(tool, library, folder, name, changed, missing)
    inputs = [Path(__file__).resolve(), Path(resources.__file__), Path(base.__file__),
              HERE/'prepare_dummy_game.py', HERE/'prepare_packets.py']
    return {
        'parents_sha256': {str(RISK.relative_to(ROOT)): RISK_PIN, str(PACKET.relative_to(ROOT)): resources.RECEIPT_SHA},
        'inputs_sha256': {str(p.relative_to(ROOT)): base.sha(p) for p in inputs},
        'tool_sha256': base.sha(tool), 'library_sha256': base.sha(library),
        'erased_game_sha256': hashlib.sha256(erased(monitored, edits).encode()).hexdigest(),
        'monitored_game_sha256': positive['model_sha256'], 'exact_queries': CHECKED, 'ghost_controls': controls,
    }


if __name__ == '__main__':
    print(json.dumps(check(), indent=2, sort_keys=True))
