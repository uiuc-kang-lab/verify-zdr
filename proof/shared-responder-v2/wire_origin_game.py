"""Instrument the issued process at the public flights and application operations."""
import re

from issued_game import generate, once

EPOCH = "(context,is_responder)"
CLIENT = EPOCH + ",E_i_pub_sent,payload1_enc,E_r_pub_rcvd,payload2_enc_rcvd"
SERVER = EPOCH + ",E_i_pub_rcvd,payload1_enc_rcvd,E_r_pub_sent,payload2_enc"
EVENTS = """
event wire_first(bitstring,bitstring,G_t,bitstring).
event wire_finish(bitstring,bitstring,G_t,bitstring).
event wire_submit(bitstring,bitstring,G_t,bitstring,G_t,bitstring,bitstring).
event client_keys(bitstring,G_t,bitstring,G_t,bitstring,key_t,key_t).
event server_keys(bitstring,G_t,bitstring,G_t,bitstring,key_t,key_t).
event request_wire(bitstring,G_t,bitstring,G_t,bitstring,bitstring,bitstring).
event request_open(bitstring,G_t,bitstring,G_t,bitstring,bitstring,bitstring).
event response_wire(bitstring,G_t,bitstring,G_t,bitstring,bitstring,bitstring).
event response_open(bitstring,G_t,bitstring,G_t,bitstring,bitstring,bitstring).
"""
COLLISION = """
query ctx:bitstring,a:bitstring,b:bitstring,x:G_t,u:bitstring;
    event(wire_first(ctx,a,x,u)) && event(wire_first(ctx,b,x,u)) ==> a=b.
"""
AGREEMENT = """
query ctx:bitstring,x:G_t,u:bitstring,y:G_t,v:bitstring,ki:key_t,kr:key_t,si:key_t,sr:key_t;
    event(client_keys(ctx,x,u,y,v,ki,kr)) && event(server_keys(ctx,x,u,y,v,si,sr)) ==> ki=si && kr=sr.
query ctx:bitstring,x:G_t,u:bitstring,y:G_t,v:bitstring,ct:bitstring,msg:bitstring,si:key_t,sr:key_t;
    event(request_wire(ctx,x,u,y,v,ct,msg)) && event(server_keys(ctx,x,u,y,v,si,sr)) ==>
    dec(ct,empty_bitstring,si,counter_to_nonce(counter_0))=injbot(msg).
query ctx:bitstring,x:G_t,u:bitstring,y:G_t,v:bitstring,ct:bitstring,msg:bitstring,ki:key_t,kr:key_t;
    event(response_wire(ctx,x,u,y,v,ct,msg)) && event(client_keys(ctx,x,u,y,v,ki,kr)) ==>
    dec(ct,empty_bitstring,kr,counter_to_nonce(counter_0))=injbot(msg).
"""
JOIN = """
query ctx:bitstring,id:bitstring,x:G_t,u:bitstring,y:G_t,v:bitstring,ct:bitstring;
    event(wire_submit(ctx,id,x,u,y,v,ct)) ==>
      event(wire_first(ctx,id,x,u)) && event(wire_finish(ctx,id,y,v)).
query ctx:bitstring,id:bitstring,x:G_t,u:bitstring,y:G_t,v:bitstring,
      a:G_t,b:bitstring,c:G_t,d:bitstring,ct:bitstring;
    event(wire_first(ctx,id,a,b)) && event(wire_finish(ctx,id,c,d)) && event(wire_submit(ctx,id,x,u,y,v,ct)) ==>
      a=x && b=u && c=y && d=v.
"""
ORIGIN = """
query ctx:bitstring,x:G_t,u:bitstring,y:G_t,v:bitstring,ct:bitstring,msg:bitstring;
    inj-event(request_open(ctx,x,u,y,v,ct,msg)) ==> inj-event(request_wire(ctx,x,u,y,v,ct,msg)).
query ctx:bitstring,x:G_t,u:bitstring,y:G_t,v:bitstring,ct:bitstring,msg:bitstring;
    inj-event(response_open(ctx,x,u,y,v,ct,msg)) ==> inj-event(response_wire(ctx,x,u,y,v,ct,msg)).
"""


def model(mode):
    original = source = generate()
    edits = []

    def change(old, new):
        nonlocal source
        source = once(source, old, new)
        edits.append((new, old))

    queries = re.findall(r"(?ms)^query\b.*?\.",source)
    if len(queries) != 4:
        raise ValueError("unexpected issued game statements")
    for index,q in enumerate(queries):
        change(q,f"(* replaced query {index} *)")
    script, = re.findall(r"(?s)\bproof\s*\{.*?\}", source)
    if mode in ("agreement","collision"):
        change(script,"set autoExpand = false.\nproof { "+("allowed_collisions; " if mode=="agreement" else "")+"expand; simplify; success }")
    change("let initiator(",EVENTS+{"agreement":AGREEMENT+JOIN, "collision":COLLISION, "origin":ORIGIN}[mode]+"\nlet initiator(")

    def before(site,event):
        change(site,"event "+event+";\n    "+site)

    before("out(c_init2resp_send, (E_i_pub_sent",
           "wire_first("+EPOCH+",(i_N_init_parties,is_initiator),E_i_pub_sent,payload1_enc)")
    before("out(c_wait_before_2nd_part, Ok)","wire_finish("+EPOCH+",(i_N_init_parties,is_initiator),E_r_pub_rcvd,payload2_enc_rcvd)")
    before("event sent_msg_initiator(S_r_pub","wire_submit("+CLIENT.replace(EPOCH,EPOCH+",(i_N_init_parties,is_initiator)",1)+",ciphertext_data_send)")
    before("out(c_wait_before_2nd_part, Ok)","client_keys("+CLIENT+",T_i_send,T_i_recv)")
    before("out(c_resp2init_send, (E_r_pub_sent, payload2_enc, Ok","server_keys("+SERVER+",T_r_recv,T_r_send)")
    for position, event, endpoint, fields in (
        ("sent_msg_initiator","request_wire",CLIENT,"ciphertext_data_send,plaintext_data_send"),
        ("rcvd_msg_responder","request_open",SERVER,"ciphertext_data_rcvd,plaintext_data_rcvd"),
        ("sent_msg_responder","response_wire",SERVER,"ciphertext_data_send,plaintext_data_send"),
        ("rcvd_msg_initiator","response_open",CLIENT,"ciphertext_data_rcvd,plaintext_data_rcvd"),
    ):
        before("event "+position+"(S_r_pub",event+"("+endpoint+","+fields+")")
    restored=source
    for new,old in reversed(edits):
        restored=once(restored,new,old)
    if restored != original:
        raise ValueError("instrumentation changed the issued process")
    return source
