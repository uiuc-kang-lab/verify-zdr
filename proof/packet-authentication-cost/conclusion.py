"""Recover the two whole-run correspondence results from the selected CV process."""
from hashlib import sha256
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PACKETS = ROOT / "proof/noise-packets"
sys.path.insert(0, str(PACKETS))
import check_dummy_game as cv
import packet_advantage_inputs as risk

QUERIES = ("initiator_receives", "responder_receives")
DIGESTS = {
    "initiator_receives": "6a2f86415dc67d31d415e029661ca77982a7a1255745c0d98bd253d0169b1874",
    "responder_receives": "bdf817fc0e02746fb5acb6ed26bb1b64826372e57f16370b65ca92f9b899ef52",
}
BINDER = ("forall plaintext, ciphertext, payload2_enc, payload2, payload1_enc, payload1, "
          "prologue_context: bitstring, counter: counter_t, T_r_send, T_r_recv: key_t, "
          "E_r_pub, E_i_pub, S_r_context: G_t")
SCOPE = (
    "let honest_session_i = true in",
    "let honest_session_r : bool = (find j <= n_S suchthat defined(E_i_pub_sent[j,context]) && pow8(E_i_pub_rcvd) = pow8(E_i_pub_sent[j,context]) then true else false) in",
    "if counter = counter_0 && Zero(plaintext_0) = Zero(plaintext_1) then",
    "get sent_counters(=side_index, =counter) in preparemsgfail else",
    "insert sent_counters(side_index, counter);",
    "if counter_rcvd <> counter_0 then processmsgfail else",
    "get rcvd_counters(=side_index, =counter_rcvd) in processmsgfail else",
    "insert rcvd_counters(side_index, counter_rcvd);",
    "let injbot(plaintext) = dec(ciphertext_rcvd, empty_bitstring, T_i_recv, counter_to_nonce(counter_rcvd)) in",
)
ARGS = cv.GAME.noise.CONTEXT_ARGS.split(", ")
TYPES = ["G_t","bitstring","G_t","bitstring","bitstring","G_t","bitstring","bitstring",
         "key_t","key_t","counter_t","bitstring","bitstring"]


def text_hash(value):
    return sha256(value.encode()).hexdigest()


def interface(game):
    cv.interface(game)
    risk.resources.check_interface(game, (PACKETS/"query_driver.rs").read_text())
    for clause in SCOPE:
        if game.count(clause)!=1:
            raise ValueError("different event scope: "+clause)
    source = re.sub(r"\(\*.*?\*\)","",game,flags=re.S)
    for key in QUERIES:
        target = cv.GAME.TARGETS[key]
        left,right=target.split(" ==> ")
        query=re.search(r"\bquery\s+([^;]+);\s*"+re.escape(left)+r"\s*==>\s*"+re.escape(right)+r"\.",source)
        if not query:
            raise ValueError("missing exact typed source query "+key)
        bound=dict(tuple(map(str.strip,field.split(":"))) for field in query[1].strip().split(","))
        if bound!=dict(zip(ARGS,TYPES)) or len(query[1].split(","))!=len(ARGS):
            raise ValueError("different source binder "+key)

    # At the sites themselves the initiator's send/receive keys must appear
    # as the responder's receive/send tuple in exactly that order.
    compact=" ".join(source.split())
    for role,side,instance,keys,transcript in (
        ("initiator","is_initiator","i_N_init_parties","T_i_send, T_i_recv",
         "E_i_pub_sent, payload1, payload1_enc, E_r_pub_rcvd, payload2_rcvd, payload2_enc_rcvd"),
        ("responder","is_responder","i_N_resp_parties","T_r_recv, T_r_send",
         "E_i_pub_rcvd, payload1_rcvd, payload1_enc_rcvd, E_r_pub_sent, payload2, payload2_enc"),
    ):
        role_key="i" if role=="initiator" else "r"
        session=f"(context,{side}, {instance})"
        for sending in (True,False):
            if sending:
                choice=("secret_bit_I, plaintext_data_0, plaintext_data_1" if role=="initiator"
                        else "secret_bit_R, plaintext_0, plaintext_1")
                invocation=f"prepare_msg({session}, {choice}, counter, T_{role_key}_send)"
                event="sent_msg_"+role
                payload="counter, ciphertext_data_send, plaintext_data_send"
            else:
                invocation=f"process_msg({session}, counter_rcvd, ciphertext_data_rcvd, T_{role_key}_recv)"
                event="rcvd_msg_"+role
                payload="counter_rcvd, ciphertext_data_rcvd, plaintext_data_rcvd"
            site=f"{invocation} in event {event}(S_r_pub, prologue, {transcript}, {keys}, {payload})"
            if compact.count(site)!=1:
                raise ValueError("different event site: "+event)


def closure(name, expression, aliases):
    todo=set(risk.resources.TIME.findall(expression))
    found={}
    while todo:
        key=todo.pop()
        if key not in aliases:
            raise ValueError("undefined alias in "+name)
        found[key]=aliases[key]
        todo.update(set(risk.resources.TIME.findall(aliases[key]))-found.keys())
    return found


def extract(transcript, saved):
    queries=cv.GAME.noise.require_complete(transcript,cv.GAME.TARGETS)
    lines=transcript.splitlines()
    definitions=re.findall(r"^RESULT (time_\d+) = (.+)$",transcript,re.M)
    aliases=dict(definitions)
    if len(aliases)!=len(definitions):
        raise ValueError("duplicate time definition")
    result={}
    additions={}
    for key in QUERIES:
        target=cv.GAME.TARGETS[key]
        statement=BINDER+"; "+target
        expression=queries[key]
        expected="RESULT Proved "+statement+" up to probability "+expression
        if lines.count(expected)!=1 or text_hash(expression)!=DIGESTS[key]:
            raise ValueError("changed binder, direction, or probability for "+key)
        selected=closure(key,expression,aliases)
        for name,definition in selected.items():
            if name in saved["time_aliases"]:
                if saved["time_aliases"][name]!=definition:
                    raise ValueError("different shared alias "+name)
            else:
                additions[name]=definition
        calls,terms=risk.flatten(expression)
        result[key]={"statement":statement,"bound":expression,"bound_sha256":DIGESTS[key],
                     "time_aliases":sorted(selected),"primitive_or_cardinality_calls":len(calls),
                     "monomials":len(terms)}
    return {"game_sha256":saved["game_sha256"],"queries":result,
            "shared_alias_receipt_sha256":risk.resources.RECEIPT_SHA,"additional_aliases":additions}


def render(value):
    import json
    return json.dumps(value,indent=2,sort_keys=True)+"\n"
