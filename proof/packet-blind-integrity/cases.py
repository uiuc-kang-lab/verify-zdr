"""Finite counting examples and an ordinary RFC 8439 packet test."""
from fractions import Fraction
from itertools import product

from estimate import require


def cases():
    # The observer is given only the previous rejection history. Its next
    # request may repeat a nonce or end the experiment.
    width, n = 8, 2
    plans = {
        "same_nonce": ((0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3)),
        "repeated_tag": ((0, 3, 5), (0, 3, 5)),
        "switch_nonce": ((0, 0, 1), (1, 6, 4)),
        "stop_after_malformed": ((None, 1, 0), None, (0, 0, 0)),
    }
    answers = {}
    for name, proposals in plans.items():
        votes = 0
        for pads in product(range(width), repeat=n):
            history = []
            while len(history) < len(proposals):
                candidate = proposals[len(history)]
                if candidate is None:
                    break
                nonce, offset, tag = candidate
                if nonce is not None and (offset+pads[nonce]) % width == tag:
                    votes += 1
                    break
                history.append(False)
        answers[name] = str(Fraction(votes, width**n))
    require(answers == {"same_nonce":"1/2","repeated_tag":"1/8","switch_nonce":"15/64",
                        "stop_after_malformed":"0"}, "changed finite ideal experiment")
    # With four repeated guesses, treating feedback as four independent trials
    # would undercount. The exact q/m bound is attained.
    require(1-Fraction(7,8)**4 < Fraction(answers["same_nonce"]), "independent trial control")
    return answers


def rfc():
    from cryptography.hazmat.primitives.ciphers import Cipher, algorithms
    from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
    key = bytes(range(128, 160))
    nonce = bytes.fromhex("070000004041424344454647")
    ad = bytes.fromhex("50515253c0c1c2c3c4c5c6c7")
    plain = (b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, "
             b"sunscreen would be it.")
    wire = ChaCha20Poly1305(key).encrypt(nonce,plain,ad)
    text, tag = wire[:-16], wire[-16:]
    require(ChaCha20Poly1305(key).decrypt(nonce,wire,ad) == plain, "RFC plaintext")
    require(tag.hex()=="1ae10b594f09e26a7e902ecbd0600691", "RFC 8439 section 2.8.2 tag")
    # For block zero, the 16-byte ChaCha state suffix is 0 (4 bytes) || nonce
    # (12 bytes) for both the IETF input and this one raw block call.
    first = Cipher(algorithms.ChaCha20(key,bytes(4)+nonce),None).encryptor().update(bytes(64))[:32]
    require(first.hex()=="7bac2b252db447af09b67a55a4e955840ae1d6731075d9eb2a9375783ed553ff",
            "RFC 8439 section 2.8.2 one-time MAC key")
    r = int.from_bytes(first[:16],"little") & 0x0ffffffc0ffffffc0ffffffc0fffffff
    s = int.from_bytes(first[16:],"little")
    buf = ad+bytes(-len(ad)%16)+text+bytes(-len(text)%16)+len(ad).to_bytes(8,"little")+len(text).to_bytes(8,"little")
    h = 0
    for i in range(0,len(buf),16):
        h = (h+int.from_bytes(buf[i:i+16]+b"\x01","little"))*r % (2**130-5)
    require((h+s) % 2**128 == int.from_bytes(tag,"little"), "RFC block-zero tag translation")
    from tester import trial, Verdict
    def observer():
        reply=yield nonce,ad,b""
        require(reply is False,"malformed record did not receive rejection")
        yield nonce,ad,wire
        raise AssertionError("observer continued after first success")
    def read_nonce(n):
        require(n==nonce,"tester queried another nonce")
        return first
    runtime=trial(4,observer(),read_nonce)
    require(runtime==Verdict(True,2,1,10),"different first-success trace or work")
    return {"tester":[runtime.accepted,runtime.attempts,runtime.oracle_calls,runtime.mac_blocks],
            "rfc8439_section":"2.8.2", "plaintext_bytes":len(plain), "ad_bytes":len(ad),
            "mac_blocks":len(buf)//16,"block0_prefix":first.hex(),"accepted_tag":tag.hex()}
