"""Reify the selected process expressions of the pinned V2 issued game under a byte interpretation."""
import hashlib
from pathlib import Path
import re

GAME = "f56409a051cd3c340b21a9a8367d1ea10be415017368141ce264af87538be513"
LEX = re.compile(r"\$?[A-Za-z_][A-Za-z0-9_']*|[0-9]+|<=|<>|&&|[^\s]")
HERE = Path(__file__).resolve().parent


def tokens(text):
    # The generated game contains nested CryptoVerif comments.
    stack = 0
    parts = []
    for block in re.split(r"(\(\*|\*\))", text):
        if block == "(*":
            stack += 1
        elif block == "*)":
            stack -= 1
            if stack < 0:
                raise ValueError("unmatched CryptoVerif close comment")
        elif stack == 0:
            parts.extend(LEX.findall(block))
    if stack:
        raise ValueError("unclosed CryptoVerif comment")
    return parts


def expr(ts, pos):
    name = ts[pos]
    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", name):
        raise ValueError("expected a term, got " + name)
    pos += 1
    args = []
    if pos < len(ts) and ts[pos] == "(":
        pos += 1
        while True:
            a, pos = expr(ts, pos)
            args.append(a)
            if ts[pos] == ")":
                pos += 1
                break
            if ts[pos] != ",":
                raise ValueError("unrecognized term syntax")
            pos += 1
    return (name, tuple(args)), pos


def one(ts, prefix):
    start = tokens(prefix)
    places = [i for i, t in enumerate(ts) if t == start[0] and ts[i:i+len(start)] == start]
    if len(places) != 1:
        raise ValueError("ambiguous declaration " + prefix)
    return places[0]


def match(ts, prefix, grammar):
    pos = one(ts, prefix)
    terms = {}
    for target in tokens(grammar):
        if target.startswith("$"):
            if target[1:] in terms:
                raise ValueError("duplicate hole " + target)
            terms[target[1:]], pos = expr(ts, pos)
        elif ts[pos] == target:
            pos += 1
        else:
            raise ValueError(f"unexpected token in {prefix}: {ts[pos]} instead of {target}")
    return terms


# Bindings and failure continuations are checked verbatim. Every expression in a
# $hole is parsed from the generated game, then lowered with its occurrence's scope.
P1 = """letfun process1(key_hash:hashkey_t,prologue:bitstring,S_r_priv:Z_t,S_r_pub:G_t,
E_i_pub_rcvd:G_t,payload1_enc_rcvd:bitstring)=
let H_r1:hashoutput_t=$h1 in let H_r2:hashoutput_t=$h2 in let es_r:G_t=$es in
if $z=zero then process1fail else
let concat_prf_output(ck_r1,k_r2:key_t)=$prf in let injbot(payload1_rcvd)=$open in (
let H_r3:hashoutput_t=$h3 in if $p=empty_bitstring then $ok else process1fail) else (process1fail)."""
P2 = """letfun prepare2(key_hash:hashkey_t,E_i_pub_rcvd:G_t,H_r3:hashoutput_t,
ck_r1:hashoutput_t,payload2:bitstring)=
new E_r_priv:Z_t; let E_r_pub:G_t=$pk in let ee_r:G_t=$ee in if $z=zero then prepare2fail else
let H_r4:hashoutput_t=$h4 in let concat_prf_output(ck_r2,k_r4:key_t)=$prf in
let payload2_enc:bitstring=$enc in let H_r5:hashoutput_t=$h5 in
let concat_two_keys(T_r_recv:key_t,T_r_send:key_t)=$split in $ok."""
ROLE = """let responder(context<=n_C,key_hash:hashkey_t,prologue:bitstring,S_r_priv:Z_t,S_r_pub:G_t,secret_bit_R:bool)=
!i_N_resp_parties<=n_S in(c_init2resp_recv,(E_i_pub_rcvd:G_t,payload1_enc_rcvd:bitstring));
get v2_peer_used(=(context,is_responder)) in yield else insert v2_peer_used((context,is_responder));
let payload2=$p2 in let honest_session_r:bool=(find j<=n_S suchthat defined(E_i_pub_sent[j,context]) &&
pow8(E_i_pub_rcvd)=pow8(E_i_pub_sent[j,context]) then true else false) in
let process1succ(H_r3:hashoutput_t,ck_r1:hashoutput_t,payload1_rcvd:bitstring)=$p1 in
let prepare2succ(E_r_priv:Z_t,E_r_pub_sent:G_t,T_r_recv:key_t,T_r_send:key_t,H_r5:hashoutput_t,payload2_enc:bitstring)=$prep in
if not(honest_session_r) then out(c_resp2init_send,($ep,$ec,$es,$ef)) else out(c_resp2init_send,($hp,$hc,$hs,$hf));"""

ENROLL = """in(c_new_context,(previous:v2_cursor_t,challenge:bitstring));
if v2_admitted(v2_profile,challenge) then get v2_state(=previous,current:v2_state_t) in get v2_spent(=previous) in yield else
insert v2_spent(previous);let cursor=v2_next((i_C,is_responder)) in new S_r_priv:Z_t;
let S_r_pub=$pk in let prologue=$binding in new issuer_coins:v2_coins_t;
let issued=v2_step(current,issuer_coins,prologue) in insert v2_state(cursor,v2_after(issued));
if v2_usable(issued) then (let doc=v2_document(issued) in let offer=v2_offer(G_to_bitstring(S_r_pub),v2_profile,doc) in
out(c_context_ready,(cursor,v2_ready(packet_frame(challenge),packet_frame(offer))));
(initiator(i_C,key_hash,prologue,S_r_pub,secret_bit)|responder(i_C,key_hash,prologue,S_r_priv,S_r_pub,secret_bit)))
else out(c_context_ready,(cursor,v2_refused)))"""
HELPERS = {
    'v2_binding': ('challenge:bitstring,pk:G_t', ('challenge','pk')),
    'DH': ('group_element:G_t,exponent:Z_t', ('group_element','exponent')),
    'mix_hash_G': ('key_hash:hashkey_t,prev_hash:hashoutput_t,value:G_t', ('key_hash','prev_hash','value')),
    'mix_hash_bitstring': ('key_hash:hashkey_t,prev_hash:hashoutput_t,value:bitstring', ('key_hash','prev_hash','value')),
    'dec_ad_hash': ('ciphertext:bitstring,current_hash:hashoutput_t,k:key_t,n:nonce_t', ('ciphertext','current_hash','k','n')),
    'enc_bitstring': ('plaintext:bitstring,current_hash:hashoutput_t,k:key_t,n:nonce_t', ('plaintext','current_hash','k','n')),
}

P1BINDS = ('h1:H_r1', 'h2:H_r2', 'es:es_r', 'z:', 'prf:ck_r1,k_r2', 'open:payload1_rcvd', 'h3:H_r3', 'p:', 'ok:')
P2BINDS = ('pk:E_r_pub', 'ee:ee_r', 'z:', 'h4:H_r4', 'prf:ck_r2,k_r4', 'enc:payload2_enc', 'h5:H_r5', 'split:T_r_recv,T_r_send', 'ok:')
RBINDS = ('p2:payload2','p1:H_r3,ck_r1,payload1_rcvd','prep:E_r_priv,E_r_pub_sent,T_r_recv,T_r_send,H_r5,payload2_enc',
          'ep:','ec:','es:','ef:','hp:','hc:','hs:','hf:')


# The concrete interpretation below is tied to these specific symbol sorts,
# argument orders, macro slots and split constructors, even for negative runs.
DECLARATIONS = (
    "expand DH_X25519_expth(G_t,Z_t,g,exp,mult,G8_t,g8,exp_div8,exp_div8',pow8,G8_to_G,zero,zero8).",
    "expand AEAD_nonce(key_t,bitstring,bitstring,bitstring,nonce_t,enc,dec,injbot,Zero,P_enc,P_encctxt).",
    "expand CollisionResistant_hash_2(hashkey_t,hashoutput_t,bitstring,hashoutput_t,hash,hash_oracle,P_hash).",
    "fun G_to_bitstring(G_t):bitstring [data].",
    "fun hashoutput_to_bitstring(hashoutput_t):bitstring [data].",
    "const hash_construction_identifier:hashoutput_t.",
    "fun HKDF0(hashoutput_t,G_t):prfoutput_t.",
    "expand PRF(hashoutput_t,empty_t,twokeys_t,HKDF2,Pprf).",
    "const empty_val:empty_t.",
    "expand split_2(prfoutput_t,hashoutput_t,key_t,concat_prf_output,ck,k).",
    "expand split_2(twokeys_t,key_t,key_t,concat_two_keys,T_i_send,T_i_recv).",
    "fun packet_join(bitstring,bitstring):bitstring.",
    "fun packet_frame(bitstring):bitstring.",
    "fun v2_binding_input(bitstring,bitstring,bitstring):bitstring.",
    "fun v2_deployment_input(bitstring):bitstring.",
    "fun v2_sha256(bitstring):bitstring.",
)


def generated(source):
    ts = tokens(source)
    for declaration in DECLARATIONS:
        one(ts, declaration)
    helpers = {}
    for name,(sig, params) in HELPERS.items():
        helpers[name] = (params, match(ts, "letfun "+name+"(", f"letfun {name}({sig})=$body.")['body'])
    constants = {'nonce_0':'0u64','g':'BASE','empty_bitstring':'Seq::empty()', 'empty_val':'Seq::empty()',
                 'hash_construction_identifier':'nk::protocol_model()', 'Ok':'CvStatus::Protected', 'v2_profile':'deployment_fields'}
    def render(tree, scope):
        name,children=tree
        if not children:
            if name in scope:
                return scope[name]
            if name not in constants:
                raise ValueError("unknown issued variable " + name)
            return constants[name]
        args=[render(a,scope) for a in children]
        if name in helpers:
            names,body=helpers[name]
            if len(args) != len(names):
                raise ValueError("invalid helper arity " + name)
            return render(body, dict(zip(names, args)))
        if name in ('G_to_bitstring','hashoutput_to_bitstring'):
            a,=args
            return a
        if name=='v2_sha256':
            v,=args
            return f'S::digest({v})@'
        if name=='v2_deployment_input':
            v,=args
            return f'(preimage::DEPLOYMENT@+{v})'
        if name=='v2_binding_input':
            ch,pk,dep=args
            return f'(preimage::BINDING@+preimage::NOISE@+{ch}+{pk}+{dep})'
        if name=='exp':
            point,secret=args
            return f'K::public_model({secret})' if point=='BASE' else f'K::dh_model({secret},{point})'
        if name=='hash':
            _,h,v=args
            return f'K::sha({h}+{v})'
        if name in ('HKDF0','HKDF2'):
            ck,ikm=args
            if name=='HKDF0':
                ikm += '.unwrap()'
            return f'(nk::hkdf_first::<K>({ck},{ikm}),nk::hkdf_second::<K>({ck},{ikm}))'
        if name in ('dec','enc'):
            data,ad,key,nonce=args
            op='open_model' if name=='dec' else 'seal_model'
            return f'K::{op}({key},{nonce},{ad},{data})'
        if name in ('process1succ','prepare2succ'):
            if len(args)!=(3 if name=='process1succ' else 6):
                raise ValueError("invalid success tuple")
            return 'Some(('+','.join(args)+'))'
        if name in ('process1','prepare2'):
            if len(args)!=(6 if name=='process1' else 5):
                raise ValueError("invalid responder call arity")
            return f'{name}::<K>('+','.join(args+(['fresh'] if name=='prepare2' else []))+')'
        if name=='Leak':
            r,t=args
            return f'CvStatus::External({r},{t})'
        if name=='packet_join':
            p,t=args
            return f'({p}+{t})'
        if name=='packet_frame':
            data,=args
            return f'effects::frame({data})'
        raise ValueError("unknown issued primitive "+name)

    def lower(name,pattern,params,bindings):
        ext=match(ts, ('let responder(' if name=='role' else 'letfun '+name+'('), pattern)
        scope={p:'v_'+p for p in params}
        result={}
        for spec in bindings:
            key, new = spec.split(':')
            result[key]=render(ext[key], scope)
            scope.update({n:'v_'+n for n in new.split(',') if n})
        return result

    first=lower('process1',P1,('key_hash','prologue','S_r_priv','S_r_pub','E_i_pub_rcvd','payload1_enc_rcvd'),P1BINDS)
    second=lower('prepare2',P2,('key_hash','E_i_pub_rcvd','H_r3','ck_r1','payload2','E_r_priv'),P2BINDS)
    role=lower('role',ROLE,('key_hash','prologue','S_r_priv','S_r_pub','E_i_pub_rcvd','payload1_enc_rcvd'),RBINDS)
    enrol=match(ts,"in(c_new_context,",ENROLL)
    enrol={'pk':render(enrol['pk'],{'S_r_priv':'stat'}),
           'binding':render(enrol['binding'],{'challenge':'challenge','S_r_pub':'public'})}
    data=(HERE/'expressions.rs.in').read_text()
    for label, values in [('first',first),('second',second),('role',role),('enrol',enrol)]:
        for key, value in values.items():
            target='@'+label+'_'+key+'@'
            if data.count(target)!=1:
                raise ValueError(f'missing template use of {target}')
            data=data.replace(target,value)
    return data


def generate(game):
    if hashlib.sha256(game.encode()).hexdigest()!=GAME:
        raise ValueError('different issued game')
    return generated(game)
