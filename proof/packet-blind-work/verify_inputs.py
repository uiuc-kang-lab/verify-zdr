"""Bind each printed maximum to every definition of its variable in that numbered game."""
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

from work import SLOTS, GAME, require


def inspect_tree(text):
    games=list(re.finditer(r"^Game (\d+) is\n",text,re.M))
    require(len(games)==140 and len(set(m[1] for m in games))==len(games),"different proof game tree")
    bodies={int(g[1]):text[g.end():games[j+1].start() if j+1<len(games) else len(text)] for j,g in enumerate(games)}
    evidence={}
    for leaf,(number,field,port,_,_) in SLOTS.items():
        body=bodies[number]
        # The selected process uses an oracles rendering in CryptoVerif's
        # proof file. A declaration or assignment elsewhere is not an input.
        typed=re.compile(r"\b"+re.escape(field)+r"\s*:\s*bitstring\b")
        bindings=[line.strip() for line in body.splitlines() if typed.search(line)]
        plain_assign=re.compile(r"^\s*"+field+r"\s*(?:<-|:=)",re.M)
        expected_count={0:1,23:1,24:2,25:1,26:3}[leaf]
        require(len(bindings)==expected_count and not plain_assign.search(body),"missing/extra transformed input declaration")
        first=r"counter_rcvd_\d+: counter_t" if port=="c_N_init_recv" else r"E_[ri]_pub_rcvd_\d+: G_t"
        grammar=re.compile(re.escape(port)+r"\("+first+r", "+re.escape(field)+r": bitstring\) :=")
        require(all(grammar.fullmatch(line) for line in bindings),"length is not the ciphertext input on the expected port")
        evidence[str(leaf)]={"game":number,"field":field,"port":port,"all_typed_bindings":bindings}
    return evidence


def replay(where,root):
    packets=root/"proof/noise-packets"
    sys.path.insert(0,str(packets));import query_resources as resources
    prior=resources.underlying()
    game=where/"packet.cv"; proof=where/"proof.txt"
    game.write_text(resources.generate())
    require(sha256(game.read_bytes()).hexdigest()==GAME==prior["game_sha256"],"different signed input")
    cv=root/".tools/formal/cryptoverif2.13"
    tool=cv/"cryptoverif";lib=cv/"examples/noiseNK/mylib.cvl"
    for p,key in ((tool,"tool_sha256"),(lib,"library_sha256")):
        require(sha256(p.read_bytes()).hexdigest()==prior[key],"unrecognized "+key)
    subprocess.run([tool,"-lib",lib.with_suffix(""),"-o",where,"-oproof",proof,game],cwd=where,
                   stderr=subprocess.STDOUT,stdout=subprocess.DEVNULL,check=True)
    text=proof.read_text()
    require(prior["bit_secrecy"] in text and all("RESULT "+n+" = "+rhs in text for n,rhs in prior["time_aliases"].items()),
            "different signed expression or runtime domain")
    good=inspect_tree(text)
    changes=[("crossed_response_port","c_N_init_recv","c_N_resp_recv",106, "ciphertext_data_rcvd_2"),
             ("substituted_handshake_field","payload1_enc_rcvd_1: bitstring","other_field: bitstring",74,"payload1_enc_rcvd_1")]
    for _,old,new,game_id,variable in changes:
        start=text.index(f"Game {game_id} is\n");region=text[start:]
        line=next(l for l in region.splitlines() if old in l and re.search(r"\b"+variable+r": bitstring",l) and ":=" in l)
        modified=text[:start]+region.replace(line,line.replace(old,new),1)
        try:inspect_tree(modified)
        except ValueError:continue
        raise ValueError("accepted a changed transformed binder")
    return good
