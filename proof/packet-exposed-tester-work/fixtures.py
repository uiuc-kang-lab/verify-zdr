"""Public RFC 8439 and source-size regression cases for the stopped tester."""
from copy import deepcopy
from hashlib import shake_256

from cryptography.hazmat.primitives.ciphers import Cipher, algorithms
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305

import estimate_work as e


def rfc(tester):
    key=bytes(range(128,160)); nonce=bytes.fromhex("070000004041424344454647")
    ad=bytes.fromhex("50515253c0c1c2c3c4c5c6c7")
    plain=(b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, "
           b"sunscreen would be it.")
    expected=ChaCha20Poly1305(key).encrypt(nonce,plain,ad)
    e.require(expected[-16:].hex()=="1ae10b594f09e26a7e902ecbd0600691","different RFC fixture")
    calls=[]
    def block(n,c):
        calls.append((n,c))
        suffix=c.to_bytes(4,"little")+n
        return Cipher(algorithms.ChaCha20(key,suffix),None).encryptor().update(bytes(64))
    def observer():
        reply=yield "seal",nonce,ad,plain
        e.require(reply==("cipher",expected),"RFC wire mismatch")
        replay=yield "open",nonce,ad,reply[1]
        e.require(replay==("plain",plain),"missing exact replay")
        short=yield "open",nonce,ad,b""
        e.require(short==("bottom",),"short record received plaintext")
        rejected=yield "open",nonce,ad,expected[:-1]+bytes([expected[-1]^1])
        e.require(rejected==("bottom",),"invalid fixture tag accepted")
    result,work=tester.run(observer(),block,3,5,len(plain),len(plain),len(ad))
    e.require(not result and calls==[(nonce,i) for i in (0,1,2,0)] and
              work==dict(turns=5,seals=1,opens=3,novel=1,replays=1,malformed=1,zero=2,stream=2,xor=114,
                         mac=20,auth_bytes=252,compare_tag=1,lookup_bytes=308,seal_return=130,replay_return=114),
              "changed RFC stopped path")
    def early():
        yield "open",nonce,ad,expected
        raise AssertionError("observer continued beyond its first novel acceptance")
    calls.clear()
    hit,first=tester.run(early(),block,3,5,len(plain),len(plain),len(ad))
    e.require(hit and calls==[(nonce,0)] and first["turns"]==1 and first["mac"]==10,"incorrect first hit")
    return {"published_tag_hex":expected[-16:].hex(),"replay_malformed_then_reject":work,"first_hit":first}


def endpoints(data,tester):
    out=[]
    for row in data["rows"]:
        costs=row["branches"];p=costs["seal"]["xor"];q=row["opens"]
        a=costs["seal"]["auth_bytes"]-p;d=costs["novel"]["auth_bytes"]-a
        ad=bytes(a);nonce=bytes(12);plain=bytes([33])*p
        tight={}
        for branch in ("novel","replay"):
            calls=[]
            def oracle(n,c):
                calls.append((n,c))
                return shake_256(b"public deterministic fixture"+n+c.to_bytes(4,"little")).digest(64)
            def driver():
                returned=yield "seal",nonce,ad,plain
                wire=returned[1]
                packet=wire if branch=="replay" else bytes(d)+bytes([255])*16
                for _ in range(q):
                    reply=yield "open",nonce,ad,packet
                    e.require(reply==(("plain",plain) if branch=="replay" else ("bottom",)),"wrong branch")
            hit,work=tester.run(driver(),oracle,q,q+2,p,d,a)
            expected=[(nonce,0)]+[(nonce,i+1) for i in range((p+63)//64)]
            if branch=="novel":expected += [(nonce,0)]*q
            e.require(not hit and calls==expected and work["opens"]==q,"changed ordered oracle log")
            for m in e.METRICS:
                e.require(work[m]==costs["seal"][m]+q*costs[branch][m],"changed metric "+m)
            tight[branch]={m:work[m] for m in ("zero","stream","mac","xor","replay_return")}
        out.append({"leaf":row["leaf"],"runs":tight})
    return out


def prices(data,other):
    cert={"work_scope_sha256":data["work_scope_sha256"],"unit":"abstract work units","basis":"conditional MAC and replay-byte weighting",
          "rates":dict.fromkeys(e.FEES,0)}
    cert["rates"].update(mac=1,replay_return=1)
    priced=e.price(data,cert)
    e.require([int(r["additional_upper"]) for r in priced["per_leaf"]]==[17428,65292,6,12],"priced mutually exclusive branches incorrectly")
    e.require(all(r["total_upper"] is None for r in priced["per_leaf"]),"unknown signed time became zero")
    for why in ("scope","rates","negative","boolean","float"):
        bad=deepcopy(cert)
        if why=="scope":bad["work_scope_sha256"]=other["work_scope_sha256"]
        if why=="rates":del bad["rates"]["turn"]
        if why=="negative":bad["rates"]["turn"]=-1
        if why=="boolean":bad["rates"]["turn"]=True
        if why=="float":bad["rates"]["turn"]=0.1
        try:e.price(data,bad)
        except ValueError:pass
        else:raise AssertionError("accepted "+why)
    return priced


def combined_times(root,workload):
    """Reuse the original frontier's unit-cost example to exercise addition to each signed alias."""
    import estimate
    sheet=estimate.frontier(root)
    _,rt=sheet.modules(root)
    scenario=deepcopy(workload)
    scenario["runtime"]=rt.template(2,3,64,operation_upper="1",adversary_upper="20")
    data=e.report(root,scenario,"source_sized")
    cert={"work_scope_sha256":data["work_scope_sha256"],"unit":"example runtime units",
          "basis":"frontier example and one unit per MAC block, zero for the other wrapper metrics",
          "rates":dict.fromkeys(e.FEES,0)}
    cert["rates"]["mac"]=1
    out=e.price(data,cert)
    original=[int(row["signed_time"]["upper"]) for row in data["rows"]]
    combined=[int(row["total_upper"]) for row in out["per_leaf"]]
    e.require(original==[202,203,205,201] and combined==[2256,7887,211,213],"signed per-alias time composition")
    return {"source_time":original,**out}
