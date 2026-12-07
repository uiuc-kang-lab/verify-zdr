"""Finite streaming distinguisher for one encryption under a single full-block oracle."""
from dataclasses import dataclass, asdict
from hmac import compare_digest

P = 2**130 - 5
MASK = 0x0ffffffc0ffffffc0ffffffc0fffffff
MAX_BODY = 64*(2**32-1)-1

@dataclass
class Work:
    turns:int=0
    seals:int=0
    opens:int=0
    novel:int=0
    replays:int=0
    malformed:int=0
    zero:int=0
    stream:int=0
    xor:int=0
    mac:int=0
    auth_bytes:int=0
    compare_tag:int=0
    lookup_bytes:int=0
    seal_return:int=0
    replay_return:int=0


def authenticate(block,ad,body,work):
    r=int.from_bytes(block[:16],"little") & MASK
    pad=int.from_bytes(block[16:32],"little")
    value=0
    for field in (ad,body):
        for start in range(0,len(field),16):
            chunk=bytes(field[start:start+16]).ljust(16,b"\0")
            value=(value+int.from_bytes(chunk+b"\1","little"))*r % P
            work.mac+=1
    sizes=len(ad).to_bytes(8,"little")+len(body).to_bytes(8,"little")+b"\1"
    value=(value+int.from_bytes(sizes,"little"))*r % P
    work.mac+=1
    work.auth_bytes+=len(ad)+len(body)
    return ((value+pad) % 2**128).to_bytes(16,"little")


def run(policy,block,q,steps,plain_max,body_max,ad_max):
    if any(type(x) is not int or x<0 for x in (q,steps,plain_max,body_max,ad_max)):
        raise ValueError("expected finite integer domains")
    if max(plain_max,body_max)>MAX_BODY or ad_max>=2**64:
        raise ValueError("unsupported provider domain")
    seen=None
    reply=None
    work=Work()
    def fetch(nonce,counter):
        output=block(nonce,counter)
        if type(output) is not bytes or len(output)!=64:
            raise ValueError("expected a 64-byte oracle response")
        if counter==0:work.zero+=1
        else:work.stream+=1
        return output
    for _ in range(steps):
        work.turns+=1
        try:cmd=policy.send(reply)
        except StopIteration:break
        if cmd is None:break
        op,nonce,ad,data=cmd
        if not all(type(x) is bytes for x in (nonce,ad,data)):
            raise ValueError("expected immutable packet inputs")
        if op=="seal":
            if seen is not None:break
            if len(nonce)!=12 or len(data)>plain_max or len(ad)>ad_max:
                raise ValueError("encryption outside the declared game")
            work.seals+=1
            zero=fetch(nonce,0)
            payload=bytearray()
            for start in range(0,len(data),64):
                material=fetch(nonce,1+start//64)
                part=data[start:start+64]
                payload.extend(x^y for x,y in zip(part,material))
                work.xor+=len(part)
            tag=authenticate(zero,ad,payload,work)
            wire=bytes(payload)+tag
            seen=(nonce,ad,wire,data)
            work.seal_return+=len(wire)
            reply=("cipher",wire)
        elif op=="open":
            if work.opens==q:break
            work.opens+=1
            if len(nonce)!=12 or len(data)<16 or len(data)-16>MAX_BODY or len(ad)>=2**64:
                work.malformed+=1
                reply=("bottom",)
                continue
            if len(data)-16>body_max or len(ad)>ad_max:
                raise ValueError("complete candidate outside the declared game")
            if seen is not None:
                # Logical upper on tuple-comparison bytes, including 12 nonce and 16 tag bytes.
                work.lookup_bytes+=12+len(ad)+len(data)
                if seen[0]==nonce and seen[1]==ad and seen[2]==data:
                    work.replays+=1
                    work.replay_return+=len(seen[3])
                    reply=("plain",seen[3])
                    continue
            work.novel+=1
            body=memoryview(data)[:-16]
            tag=authenticate(fetch(nonce,0),ad,body,work)
            work.compare_tag+=1
            if compare_digest(data[-16:],tag):return True,asdict(work)
            reply=("bottom",)
        else:raise ValueError("unknown input command")
    return False,asdict(work)
