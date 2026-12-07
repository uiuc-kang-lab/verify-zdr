"""Streaming first-success tester for the abstract one-key block-zero experiment."""
from dataclasses import dataclass

P = 2**130-5
CLAMP = 0x0ffffffc0ffffffc0ffffffc0fffffff


@dataclass(frozen=True)
class Verdict:
    accepted: bool
    attempts: int
    oracle_calls: int
    mac_blocks: int


def trial(queries, observer, block0):
    """observer is a coroutine yielding None or (nonce12, AD, wire).

    It receives only False after an unsuccessful query. block0 is the trusted
    oracle interface, returning a 32-byte prefix for its 12-byte nonce.
    """
    if type(queries) is not int or queries<0:
        raise ValueError("expected a finite nonnegative decryption cap")
    attempts = calls = work = 0
    while attempts < queries:
        try:
            candidate = next(observer) if attempts == 0 else observer.send(False)
        except StopIteration:
            break
        if candidate is None:
            break
        nonce, ad, wire = candidate
        attempts += 1
        if not all(type(x) is bytes for x in (nonce,ad,wire)):
            raise ValueError("expected byte strings")
        if len(nonce)!=12 or len(wire)<16 or len(ad)>=2**64 or (len(wire)-16)//64>=2**32-1:
            continue
        material = block0(nonce)
        if type(material) is not bytes or len(material)!=32:
            raise ValueError("invalid block-zero oracle response width")
        calls += 1
        r = int.from_bytes(material[:16],"little") & CLAMP
        s = int.from_bytes(material[16:],"little")
        h = 0
        length = len(wire)-16
        payload = memoryview(wire)[:length]
        for data in (ad,payload):
            for start in range(0,len(data),16):
                part = bytes(data[start:start+16]).ljust(16,b"\x00")
                h = (h+int.from_bytes(part+b"\x01","little"))*r % P
                work += 1
        word = len(ad).to_bytes(8,"little")+length.to_bytes(8,"little")+b"\x01"
        h = (h+int.from_bytes(word,"little"))*r % P
        work += 1
        if ((h+s) % 2**128).to_bytes(16,"little")==wire[-16:]:
            return Verdict(True,attempts,calls,work)
    return Verdict(False,attempts,calls,work)
