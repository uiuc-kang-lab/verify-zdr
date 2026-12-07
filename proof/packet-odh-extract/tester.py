"""One-pair Game 9 testers. An expansion tester receives only a one-key HMAC oracle."""
from hashlib import sha256
import hmac

def word(x):
    if type(x) is not bytes or len(x)!=32:raise ValueError("expected one 32-byte word")
    return x

def mac(k,x):return hmac.digest(word(k),x,sha256)

def expand(oracle):
    first=word(oracle(b"\x01"))
    return first,word(oracle(first+b"\x02"))

def full(z,salt):return expand_key(mac(salt,word(z)))

def expand_key(prk):return expand(lambda message:mac(prk,message))

def run(policy,pub,equivalent,mode,targets,sides,new_target,related):
    if mode not in ("filtered","routed") or any(type(n) is not int or n<0 for n in (targets,sides)):
        raise ValueError("different primitive mode or quotas")
    log=[];cache={};t=s=e=0
    for _ in range(targets+sides):
        query=policy(pub,tuple(log))
        if query is None:break
        tag,peer,salt=query;word(salt)
        if tag not in ("target","a","b") or (tag=="target")!=(peer is None):raise ValueError("invalid query")
        side=tag!="target";same=side and equivalent(peer,pub[1] if tag=="a" else pub[0])
        target=not side or (same and mode=="routed")
        if (side and s==sides) or (target and t==targets):break
        s+=int(side);t+=int(target)
        if target:
            if salt not in cache:cache[salt]=new_target(len(cache),salt)
            reply=cache[salt]
        elif same:reply=None
        else:reply=related(tag,peer,salt);e+=1
        if reply is not None:
            if type(reply) is not tuple or len(reply)!=2:raise ValueError("invalid pair reply")
            word(reply[0]);word(reply[1])
        log.append((query,reply))
    return tuple(log),{"targets":t,"sides":s,"related_answers":e,"fresh_salts":len(cache)}

def extract(policy,pub,equivalent,mode,targets,sides,prk_oracle,related):
    # The tester has the original public powers, target PRK and full side ports.
    def fresh(_,salt):return expand_key(word(prk_oracle(salt)))
    log,m=run(policy,pub,equivalent,mode,targets,sides,fresh,related)
    m.update(prk_queries=m["fresh_salts"],side_oracle_calls=m["related_answers"],
             local_hmac_calls=2*m["fresh_salts"],local_sha256_blocks=8*m["fresh_salts"])
    return log,m

def expansion(policy,setup,equivalent,mode,targets,sides,index,oracle,draw):
    if type(index) is not int or not 0<=index<targets:raise ValueError("invalid HMAC slot")
    # Fresh ordinary DH setup is sampled locally, independently of challenge O.
    pub,other_dh=setup()
    challenge=local=random_bytes=0
    def uniform():
        nonlocal random_bytes
        random_bytes+=32;return word(draw())
    def ask(m):
        nonlocal challenge
        challenge+=1;return word(oracle(m))
    def fresh(i,salt):
        nonlocal local
        if i<index:return uniform(),uniform()
        if i==index:return expand(ask)
        local+=2;return expand_key(uniform())
    def related(tag,peer,salt):
        nonlocal local
        local+=3;return full(other_dh(tag,peer),salt)
    log,m=run(policy,pub,equivalent,mode,targets,sides,fresh,related)
    m.update(hmac_challenge_queries=challenge,local_hmac_calls=local,local_sha256_blocks=4*local,
             side_dh_evaluations=m["related_answers"],random_bytes=random_bytes)
    return log,m
