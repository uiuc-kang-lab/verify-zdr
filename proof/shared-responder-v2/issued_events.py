"""Add erasable correspondence events at the actual game expressions."""
import re

from issued_game import HERE, once

CONTEXT = "v2_next((context,is_responder)),S_r_pub,prologue"
PAIR = CONTEXT + ",E_i_pub_rcvd,payload1_enc_rcvd,E_r_pub_sent,payload2_enc,T_r_recv,T_r_send"
PUB = "cursor,S_r_pub,challenge,prologue,issued"
STATEMENTS = ("v2_advance","v2_published","v2_first","v2_claim","v2_split","v2_sent","v2_opened")


def instrument(source):
    changes = []

    def change(old,new):
        nonlocal source
        source = once(source,old,new)
        changes.append((new,old))

    original = source
    queries = re.findall(r"(?ms)^query\b.*?\.",source)
    if len(queries) != 4:
        raise ValueError("unexpected computational query set")
    for i,q in enumerate(queries):
        change(q, f"(* computational query {i} *)")
    script, = re.findall(r"(?s)\bproof\s*\{.*?\}",source)
    change(script,"set autoExpand = false.\nproof { allowed_collisions; expand; simplify; success }")
    change("let initiator(",(HERE/"issued_events.cv.in").read_text()+"\nlet initiator(")
    genesis = "insert v2_state(v2_genesis,v2_initial(issuer_seed,v2_profile));"
    change(genesis,"event v2_live(v2_genesis,v2_initial(issuer_seed,v2_profile));\n  "+genesis)
    successor = "insert v2_state(cursor,v2_after(issued));"
    change(successor,"""
    event v2_advance(previous,current,cursor,S_r_pub,challenge,prologue,issuer_coins,issued,v2_after(issued));
    event v2_live(cursor,v2_after(issued));
    event v2_requested("""+PUB+");\n    "+successor)
    ready = "out(c_context_ready,(cursor,v2_ready(packet_frame(challenge),packet_frame(offer))));"
    change(ready, "event v2_published("+PUB+",packet_frame(challenge),packet_frame(offer));\n      "
           +"event v2_registered(cursor,S_r_pub,prologue);\n      "+ready)
    first = "out(c_init2resp_send, (E_i_pub_sent"
    change(first,"event v2_first("+CONTEXT+",E_i_pub_sent,payload1_enc);\n    "+first)
    claim = "insert v2_peer_used((context,is_responder));"
    change(claim,claim+"\n  event v2_claim("+CONTEXT+",E_i_pub_rcvd,payload1_enc_rcvd,exp(g,S_r_priv));")
    guard = "if not(honest_session_r) then"
    change(guard,"event v2_split("+PAIR+");\n    "+guard)
    for site,event,fields in [
            ("event sent_msg_responder(S_r_pub", "v2_sent", "counter,ciphertext_data_send,plaintext_data_send"),
            ("event rcvd_msg_responder(S_r_pub", "v2_opened", "counter_rcvd,ciphertext_data_rcvd,plaintext_data_rcvd")]:
        change(site,"event "+event+"("+PAIR+","+fields+");\n      "+site)
    erased=source
    for new,old in reversed(changes):
        erased=once(erased,new,old)
    if erased != original:
        raise ValueError("monitor changed the underlying game")
    return source
