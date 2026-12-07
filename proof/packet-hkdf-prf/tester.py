"""One-key HMAC testers. The challenger is callable and its key stays private."""
from hashlib import sha256
import hmac

def mac(k,x):
    if type(k) is not bytes or len(k)!=32 or type(x) is not bytes:
        raise ValueError("32-byte HMAC key and byte message required")
    return hmac.digest(k,x,sha256)

def run(policy,cap,mode,challenge,draw,index=None):
    if type(cap) is not int or cap<0 or mode not in ("extract","expand"):
        raise ValueError("invalid tester")
    if mode=="expand" and (type(index) is not int or not 0<=index<cap):
        raise ValueError("expand slot outside quota")
    cache={};history=[];metrics={"challenge_queries":0,"local_hmac_calls":0,"random_bytes":0}
    def uniform():
        v=draw()
        if type(v) is not bytes or len(v)!=32:raise ValueError("expected a 32-byte draw")
        metrics["random_bytes"]+=32
        return v
    def ask(msg):
        metrics["challenge_queries"]+=1
        v=challenge(msg)
        if type(v) is not bytes or len(v)!=32:raise ValueError("expected a 32-byte oracle reply")
        return v
    def ordinary(k):
        metrics["local_hmac_calls"]+=2
        t=mac(k,b"\x01")
        return t,mac(k,t+b"\x02")
    for _ in range(cap):
        x=policy(tuple(history))
        if x is None:break
        if type(x) is not bytes or len(x) not in (0,32):raise ValueError("expected a represented HKDF input")
        if x not in cache:
            i=len(cache)
            if mode=="extract":
                cache[x]=ordinary(ask(x))
            elif i<index:
                cache[x]=(uniform(),uniform())
            elif i==index:
                t=ask(b"\x01");cache[x]=(t,ask(t+b"\x02"))
            else:
                cache[x]=ordinary(uniform())
        history.append((x,cache[x]))
    metrics["local_sha256_blocks"]=4*metrics["local_hmac_calls"]
    return tuple(history),metrics
