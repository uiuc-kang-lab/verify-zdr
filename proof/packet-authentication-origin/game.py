"""Recognize all five application events and replay the unchanged four queries."""
from pathlib import Path
import hashlib
import json
import re
import sys

from stage import PACKET, ROOT

PIN = '170b38cb626aa53671bc028cfe872e290af9ece16ffe76f19d1f2a6967626150'
GAME = '9027c2584ff9a1e7f012b659d84ab288f9209d18fc4bfc82f19a4eaf64931215'
SITES = {'initiator': [('sent_msg_initiator','send'),('rcvd_msg_initiator','receive'),('issued_receipt','receipt')],
         'responder': [('sent_msg_responder','send'),('rcvd_msg_responder','receive')]}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def once(text,part):
    if text.count(part)!=1:
        raise ValueError('changed event-bearing operand or branch '+part)
    return text.index(part)


def audit(source):
    compact=' '.join(source.split())
    p=once(compact,'let initiator(')
    r=once(compact,'let responder(')
    roles={'initiator':compact[p:r], 'responder':compact[r:once(compact,'process in(c_start,') ]}
    once(compact,'let plaintext = if_fun(secret_bit_I, plaintext_0, plaintext_1) in let ciphertext = enc(plaintext, empty_bitstring, T_i_send, counter_to_nonce(counter)) in preparemsgsucc(ciphertext, plaintext)')
    once(compact,'if counter = counter_0 && Zero(plaintext_0) = Zero(plaintext_1) then')
    once(compact,'if counter_rcvd <> counter_0 then processmsgfail else get rcvd_counters(=side_index, =counter_rcvd) in processmsgfail else insert rcvd_counters(side_index, counter_rcvd); let injbot(plaintext) = dec(ciphertext_rcvd, empty_bitstring, T_i_recv, counter_to_nonce(counter_rcvd)) in ( processmsgsucc(plaintext)')
    result={}
    for role,sites in SITES.items():
        part=roles[role]
        init=role=='initiator'
        party='init' if init else 'resp'
        local='i' if init else 'r'
        original='plaintext_data_0' if init else 'plaintext_0'
        dummy='plaintext_data_1' if init else 'plaintext_1'
        dummy_fn='dummy_request' if init else 'dummy_response'
        key_order=['T_i_send','T_i_recv'] if init else ['T_r_recv','T_r_send']
        send_key,recv_key=('T_i_send','T_i_recv') if init else ('T_r_send','T_r_recv')
        handshake=(['E_i_pub_sent','payload1','payload1_enc','E_r_pub_rcvd','payload2_rcvd','payload2_enc_rcvd'] if init
                   else ['E_i_pub_rcvd','payload1_rcvd','payload1_enc_rcvd','E_r_pub_sent','payload2','payload2_enc'])
        common=['S_r_pub','prologue',*handshake,*key_order]
        outport=f'c_N_{party}_send'
        source_id=f'(context,is_{role}, i_N_{party}_parties)'
        send_prelude=f'in(c_N_{party}_send_config, ({original}: bitstring, use_original:bool, counter: counter_t)); let {dummy} = if_fun(use_original, {original}, {dummy_fn}(Zero({original}))) in let preparemsgsucc(ciphertext_data_send: bitstring, plaintext_data_send: bitstring) = prepare_msg({source_id}, secret_bit_{local.upper()}, {original}, {dummy}, counter, {send_key}) in '
        recv_prelude=f'in(c_N_{party}_recv, (counter_rcvd: counter_t, ciphertext_data_rcvd: bitstring)); let processmsgsucc(plaintext_data_rcvd: bitstring) = process_msg({source_id}, counter_rcvd, ciphertext_data_rcvd, {recv_key}) in '
        for name,kind in sites:
            suffix=['counter','ciphertext_data_send','plaintext_data_send'] if kind=='send' else ['counter_rcvd','ciphertext_data_rcvd','plaintext_data_rcvd']
            args=common+suffix+(['wire_receipt'] if kind=='receipt' else [])
            event='event '+name+'('+', '.join(args)+')'
            once(part,event)
            if kind=='send':
                once(part,send_prelude+event+f'; out({outport}, (counter, ciphertext_data_send, packet_frame(ciphertext_data_send)))')
            elif kind=='receive':
                once(part,recv_prelude+event)
            else:
                once(part,'let wire_receipt = packet_frame(receipt_digest(ciphertext_data_rcvd)) in '+event+'; out(c_client_receipt, wire_receipt)')
            result[name]={'fields':args,'owner_input':source_id,'kind':kind}
    once(roles['initiator'],'let honest_session_i = true in')
    once(roles['responder'],'let honest_session_r : bool = (find j <= n_S suchthat defined(E_i_pub_sent[j,context]) && pow8(E_i_pub_rcvd) = pow8(E_i_pub_sent[j,context]) then true else false) in')
    return result


def replay(work):
    sys.path.insert(0,str(PACKET))
    try:
        import check_dummy_game as parent
    finally:
        sys.path.pop(0)
    path=PACKET/'length-dummy-evidence.json'
    if digest(path.read_bytes())!=PIN:
        raise ValueError('changed computational game receipt')
    receipt=json.loads(path.read_bytes())['packet']
    game=parent.generate()
    if digest(game.encode())!=GAME or receipt['game_sha256']!=GAME:
        raise ValueError('changed regenerated game')
    parent.interface(game)
    sites=audit(game)
    noise=parent.GAME.noise
    if digest(noise.TOOL.read_bytes())!=receipt['tool_sha256'] or digest(noise.LIBRARY.read_bytes())!=receipt['library_sha256']:
        raise ValueError('different CryptoVerif or library')
    parent.GAME.OUT=work
    _,output=parent.GAME.model_proof('packet',game)
    results=noise.require_complete(output,parent.GAME.TARGETS)
    negatives={}
    for label,old,new in [
        ('receive counter operand','counter_rcvd, ciphertext_data_rcvd, plaintext_data_rcvd)', 'counter_rcvd, plaintext_data_rcvd, ciphertext_data_rcvd)'),
        ('select dummy using bare data','dummy_response(Zero(plaintext_0))','dummy_response(plaintext_0)'),
        ('publish other receipt bytes','out(c_client_receipt, wire_receipt)','out(c_client_receipt, ciphertext_data_rcvd)'),
        ('reverse responder key slots','payload2_enc, T_r_recv, T_r_send, counter, ciphertext_data_send',
         'payload2_enc, T_r_send, T_r_recv, counter, ciphertext_data_send')]:
        if old not in game:
            raise ValueError('stale control '+label)
        try:
            audit(game.replace(old,new))
        except ValueError:
            negatives[label]='rejected at event or operation operands'
        else:
            raise ValueError('accepted changed '+label)
    return {'game_sha256':GAME,'source_events':sites,'query_expression_sha256':{k:digest(v.encode()) for k,v in results.items()},
            'queries':parent.GAME.TARGETS,'tool_sha256':receipt['tool_sha256'],'library_sha256':receipt['library_sha256'],
            'structural_controls':negatives}
