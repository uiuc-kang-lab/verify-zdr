"""Check addressed input tuples and resource order against the issued CryptoVerif process."""
import json
import re

from issued_game import HERE, generate
import query_resources as resources

BOUND = HERE/"issued-bound-evidence.json"
ARGUMENTS = {
    "c_start":"",
    "c_new_context":"previous:v2_cursor_t,challenge:bitstring",
    "c_config_initiator":"",
    "c_resp2init_recv":"E_r_pub_rcvd:G_t,payload2_enc_rcvd:bitstring",
    "c_N_init_send_config":"plaintext_data_0:bitstring,use_original:bool,counter:counter_t",
    "c_N_init_recv":"counter_rcvd:counter_t,ciphertext_data_rcvd:bitstring",
    "c_init2resp_recv":"E_i_pub_rcvd:G_t,payload1_enc_rcvd:bitstring",
    "c_N_resp_send_config":"plaintext_0:bitstring,use_original:bool,counter:counter_t",
    "c_N_resp_recv":"counter_rcvd:counter_t,ciphertext_data_rcvd:bitstring",
}


def check(game,driver,article):
    process = re.sub(r"\(\*.*?\*\)","",game,flags=re.S)
    _,roles = process.split("\nlet initiator(")
    initiator,rest = roles.split("\nlet responder(")
    responder,setup = rest.split("\nprocess\n")
    stages = {"initiator":initiator,"responder":responder,"process":setup}
    expected = resources.SCHEDULE | {"process":("c_start","!i_C<=n_C","c_new_context")}
    for role,source in stages.items():
        positions = re.finditer(r"!\s*(\w+)\s*<=\s*(\w+)|\bin\(\s*(\w+)\s*,",source)
        schedule = tuple(m[3] or f"!{m[1]}<={m[2]}" for m in positions)
        if schedule!=expected[role]:
            raise ValueError("unexpected issued-game replication or inputs in "+role)
    bindings = re.findall(r"\bin\((c_\w+),\s*\(([^()]*)\)\)",initiator+responder+setup)
    actual = {k:re.sub(r"\s+","",v) for k,v in bindings}
    if len(bindings)!=len(ARGUMENTS) or actual!=ARGUMENTS:
        raise ValueError("different issued-game input tuple: "+str(actual))
    cursor = "let cursor = v2_next((i_C,is_responder)) in"
    if setup.count(cursor)!=1 or setup.count("insert v2_state(v2_genesis,v2_initial(")!=1:
        raise ValueError("different responder cursor construction")
    mapping = {name:constructor for constructor,name in re.findall(r'Input::(\w+)\s*=>\s*"(c_\w+)"',driver)}
    expected_ports = {port:variant for port,(variant,_) in resources.PORTS.items()} | resources.SETUP
    if mapping!=expected_ports or set(mapping)-set(actual)!={"c_public_prologue"}:
        raise ValueError("different scheduler port names")
    counts = json.loads(BOUND.read_bytes())["outer_count_order"]
    source = article.split("pub open spec fn query_counts(",1)[1].split("pub open spec fn ceilings(",1)[0]
    channels = re.findall(r"query_driver::calls\(xs,Input::(\w+)\)",source)
    if ([mapping[p[1:]] for p in counts[:-3]]!=channels or counts[-3:]!=["n_C","n_M","n_S"]
            or "query_driver::positive(e),1nat,query_driver::positive(query_driver::client_cap(e,c))]" not in re.sub(r"\s+","",source)):
        raise ValueError("resource order differs from the issued application theorem")
    return {"replication":expected,"tuples":actual,"outer_count_order":counts}


def replies(game):
    """Read balanced output terms in source order, retaining the owning input."""
    code = re.sub(r"\(\*.*?\*\)","",game,flags=re.S).split("\nlet initiator(",1)[1]
    ports = {}
    current = None
    for m in re.finditer(r"\b(in|out)\(\s*(c_\w+)\s*,",code):
        op,channel = m.groups()
        if op=="in":
            current = channel
            ports[current] = []
            continue
        depth = 1
        for end in range(m.end(),len(code)):
            depth += (code[end]=="(") - (code[end]==")")
            if depth==0:
                break
        if depth!=0 or current is None:
            raise ValueError("unbound issued-game output")
        ports[current].append((channel,re.sub(r"\s+","",code[m.end():end])))
    g = "E_i_pub_sent"
    r = "E_r_pub_sent"
    def packet(key,tag):
        return f"packet_frame(packet_join(G_to_bitstring({key}),{tag}))"
    ciphertext = "(counter,ciphertext_data_send,packet_frame(ciphertext_data_send))"
    expected = {
        "c_start":[("c_public_hash","(key_hash,v2_profile,v2_anchor(issuer_seed),v2_genesis)")],
        "c_new_context":[("c_context_ready","(cursor,v2_ready(packet_frame(challenge),packet_frame(offer)))"),
                         ("c_context_ready","(cursor,v2_refused)")],
        "c_config_initiator":[("c_init2resp_send",f"({g},payload1_enc,{packet(g,'payload1_enc')})")],
        "c_resp2init_recv":[("c_wait_before_2nd_part","Leak(T_i_send,T_i_recv)"),("c_wait_before_2nd_part","Ok")],
        "c_init2resp_recv":[("c_resp2init_send",f"({r},payload2_enc,{s},{packet(r,'payload2_enc')})")
                            for s in ("Leak(T_r_recv,T_r_send)","Ok")],
        "c_N_init_send_config":[("c_N_init_send",ciphertext)],
        "c_N_resp_send_config":[("c_N_resp_send",ciphertext)],
        "c_N_resp_recv":[],
        "c_N_init_recv":[("c_client_receipt","wire_receipt")],
    }
    if ports!=expected:
        raise ValueError("different issued-game output tuples or ordering")
    compact = re.sub(r"\s+","",code)
    for guard in ["lethonest_session_i=truein","ifnot(honest_session_i)thenout(c_wait_before_2nd_part,Leak(T_i_send,T_i_recv))else",
                  "ifnot(honest_session_r)thenout(c_resp2init_send,","letwire_receipt=packet_frame(receipt_digest(ciphertext_data_rcvd))in"]:
        if compact.count(guard)!=1:
            raise ValueError("different reply authority or receipt computation")
    return ports
