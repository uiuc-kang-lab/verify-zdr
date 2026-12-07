#!/usr/bin/env python3
"""Verify independently owned Noise endpoints, their directional transport slots and interleaving."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile
from check_executable_observer import capture, sha, strict

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
BOUNDARY=ROOT/"tee/boundary/src"
ARTICLE=HERE/"source_transport_handoff.rs"
BASE_AUTHORITY=HERE/"response_authority_evidence.json"

def stage(work):
    if sha(BASE_AUTHORITY)!="90db643daa137c8c531d7ed66074a31f2466c830d1f0a398c446431c5fee8a5b":
        raise ValueError("unexpected production boundary authority receipt")
    actual={str(p.relative_to(ROOT)):sha(p) for p in BOUNDARY.rglob("*.rs")}
    if actual!=json.loads(BASE_AUTHORITY.read_bytes())["production_boundary_sha256"]:
        raise ValueError("production boundary source set differs from the selected release")
    dst=work/"boundary"
    shutil.copytree(BOUNDARY,dst)
    with (dst/"lib.rs").open("a") as f:
        f.write("\npub mod source_transport_handoff;\n")
    shutil.copyfile(ARTICLE,dst/ARTICLE.name)
    module = dst / "source_transport_handoff"
    module.mkdir()
    shutil.copyfile(HERE / "source_transport_handoff_pool.rs", module / "pool.rs")
    shutil.copyfile(HERE / "source_transport_handoff_exchange.rs", module / "exchange.rs")
    with (dst / ARTICLE.name).open("a") as f:
        f.write("\npub mod pool;\npub mod exchange;\n")
    src=dst/"noise_nk.rs"
    text=src.read_text()
    def add(method,clause):
        nonlocal text
        start=text.index("fn "+method)
        pos=text.index("ensures ",start)+len("ensures ")
        text=text[:pos]+clause+",\n        "+text[pos:]
    def replace(old,new,count=1):
        nonlocal text
        if text.count(old)!=count: raise ValueError("changed production anchor: "+old)
        text=text.replace(old,new)
    add("seal_once(",'''result.is_ok()==(!old(self).failed() && !old(self).send_used() && plaintext.len()<=65519 &&
            old(ciphertext).len()>=plaintext.len()+16), result matches Ok(n) ==> n==plaintext.len()+16 && !final(self).failed()''')
    add("open_once(",'''result.is_ok()==(!old(self).failed() && !old(self).receive_used() && 16<=ciphertext.len()<=65535 &&
            old(plaintext).len()>=ciphertext.len()-16 && old(self).incoming(ciphertext@).is_some()),
            result matches Ok(n) ==> n==ciphertext.len()-16 && !final(self).failed()''')
    add("initiate<P:",'result matches Some(i) ==> i.ephemeral().len()==32')
    add("finish_initiator<P:",'''result.is_some()==accepts_packet::<P>(i.chaining(),i.transcript_hash(),i.ephemeral(),second@),
            result matches Some(c) ==> !c.failed() && !c.send_used() && !c.receive_used()''')
    add("finish_responder<P:",'''result matches Some(c) ==> !c.failed() && !c.send_used() && !c.receive_used()''')
    replace("        read_relation::<P>(r.chaining(),r.transcript_hash(),r.private(),first@,ck1,h1)",
        "        ephemeral.len()==32 && read_relation::<P>(r.chaining(),r.transcript_hash(),r.private(),first@,ck1,h1)")
    text += '''
verus! {
impl<P:Primitives> Channel<P> {
    pub proof fn handoff_counters(&self)
        ensures self.send_counter()==if self.send_used() {1u64} else {0},
                self.receive_counter()==if self.receive_used() {1u64} else {0},
    {}
}
}
'''
    src.write_text(text)
    # A sender preserves its independent receiving key. Carry this already
    # true fact through the two public transport interfaces and send_request.
    for name, methods in [("freshness.rs", ["encrypt(", "seal_once("]), ("composition.rs", ["seal(", "send_request<"])]:
        src=dst/name
        text=src.read_text()
        for method in methods:
            target="transport" if method=="send_request<" else "self"
            add(method,f"forall|c:Seq<u8>| #[trigger] final({target}).incoming(c)==old({target}).incoming(c)")
        src.write_text(text)
    return dst/"lib.rs"

def runtime(work, src, verus, cargo, rustc):
    from check_flight_history import dependencies
    from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey
    from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat
    from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
    import hashlib
    import hmac

    # Cargo links as an ordinary Rust client, matching the production build.
    # Verus --compile retains spec methods in public trait metadata.
    capture([rustc, "--edition=2021", "--crate-type", "rlib", "--crate-name", "confined_boundary",
             "--out-dir", work, "-L", f"dependency={verus.parent}", "--extern",
             f"vstd={verus.parent}/libvstd.rlib", src],work)
    snow = ROOT / "tee/vendor/snow"
    lock = ROOT / "tee/Cargo.lock"
    adapter = work / "fixture"
    adapter.mkdir()
    for name in ("noise", "memory"):
        shutil.copyfile(ROOT / f"tee/src/{name}.rs", adapter / f"{name}.rs")
    shutil.copyfile(HERE / "source_transport_handoff_vectors.rs", adapter / "main.rs")
    (work / "Cargo.toml").write_text(f"""
[package]
name = "source-transport-handoff"
version = "0.1.0"
edition = "2021"
[[bin]]
name = "source-transport-handoff"
path = "fixture/main.rs"
[dependencies]
zeroize = "=1.8.2"
snow = {{path = {json.dumps(str(snow))}, default-features = false, features = ["default-resolver", "use-chacha20poly1305", "use-curve25519", "use-sha2"]}}
""")
    shutil.copyfile(lock, work / "Cargo.lock")
    capture([cargo, "metadata", "--offline", "--format-version=1"], work)
    pkgs = dependencies(work / "Cargo.lock")
    if not pkgs or not pkgs <= dependencies(lock):
        raise ValueError("fixture resolved a registry dependency outside the production lock")
    capture([cargo, "rustc", "--bin", "source-transport-handoff", "--release", "--locked", "--offline", "--",
             "-L", f"dependency={verus.parent}", "-L", f"dependency={work}",
             "--extern", f"confined_boundary={work}/libconfined_boundary.rlib"], work)
    log = capture([work / "target/release/source-transport-handoff"], work)[1]
    def seed(n):
        return X25519PrivateKey.from_private_bytes(bytes([n])*32)
    def public(key):
        return key.public_key().public_bytes(Encoding.Raw, PublicFormat.Raw)
    def digest(data):
        return hashlib.sha256(data).digest()
    def hkdf(key, message):
        extracted = hmac.digest(key, message, "sha256")
        first = hmac.digest(extracted, b"\x01", "sha256")
        return first, hmac.digest(extracted, first + b"\x02", "sha256")
    def encrypt(key, plaintext, ad=b""):
        return ChaCha20Poly1305(key).encrypt(bytes(12), plaintext, ad)

    expected = set()
    for slot in range(4):
        client, responder, static = seed(12+slot), seed(54+slot), seed(77)
        ck = b"Noise_NK_25519_ChaChaPoly_SHA256"
        transcript = digest(digest(ck+bytes([19])*32)+public(static))
        def emit(sender, other, ck, transcript):
            ad = digest(transcript + public(sender))
            ck, key = hkdf(ck, sender.exchange(other.public_key()))
            tag = encrypt(key, b"", ad)
            return ck, digest(ad+tag), public(sender)+tag
        ck, transcript, first = emit(client, static, ck, transcript)
        ck, transcript, second = emit(responder, client, ck, transcript)
        expected.add(f"handshake {slot} {first.hex()} {second.hex()}")
        kq, ks = hkdf(ck, b"")
        if slot>=3:
            continue
        letter = bytes([ord("A")+slot])
        id = b"client-"+letter
        q = b"\x01"+id+(b"private request" if slot==2 else b"question-"+letter)
        r = b"\x02"+id+b"\0"+(b"private result" if slot==2 else b"answer-"+letter)
        expected.add(f"wire {slot} {encrypt(kq,q).hex()} {encrypt(ks,r).hex()}")
    controls = ["cross-slot","wrong-state","replay","absent-slot","one-shot-handoff"]
    expected.add("controls " + " ".join(controls))
    if len(log.splitlines())!=len(expected) or set(log.splitlines())!=expected:
        raise ValueError("compiled source diverges from independently reconstructed packets\n"+log)
    return {"independent_handshakes":4,"independent_request_response_pairs":3,
            "production_handler_invocations":1,"controls":controls,"registry_packages":len(pkgs),
            "replay_sha256":digest(log.encode()).hex()}


def verify(work, verus, cargo, rustc):
    src=stage(work)
    base=[verus,"--crate-type","lib","--crate-name","confined_boundary","--num-threads","4",
          "--triggers-mode","silent","--out-dir",work]
    verified=strict([*base,"--no-cheating",src],work)
    hashes={str(p.relative_to(src.parent)):sha(p) for p in sorted(src.parent.rglob("*.rs"))}
    vectors=runtime(work,src,verus,cargo,rustc)
    return report(verus,verified,hashes,vectors,controls(work,src,base))


def controls(work,src,base):
    mutations = [
        ("use_empty_second_flight_for_initiator", ARTICLE.name, "source_transport_handoff", "Answer::complete",
         "self.initiator,&self.second).unwrap()", "self.initiator,&[0u8;48]).unwrap()"),
        ("open_with_senders_receive_key", ARTICLE.name, "source_transport_handoff", "Pair::open",
         "if request {&mut self.server} else {&mut self.client}", "if request {&mut self.client} else {&mut self.server}"),
        ("lose_addressed_update", "source_transport_handoff/pool.rs", "source_transport_handoff::pool", "Pool::step",
         "self.rows.set_and_swap(id,&mut next);", "let _=next;"),
        ("change_returned_response_bytes", "source_transport_handoff/exchange.rs", "source_transport_handoff::exchange", "Pair::exchange",
         "emitted.as_mut_slice().copy_from_slice(ciphertext);", "let _ = ciphertext;"),
    ]
    failures={}
    for name,file,module,method,correct,bad in mutations:
        path=src.parent/file
        source=path.read_text()
        if source.count(correct)!=1:
            raise ValueError("mutation anchor changed: "+name)
        path.write_text(source.replace(correct,bad))
        try:
            status,log=capture([*base,"--verify-only-module",module,"--verify-function","*"+method.split("::")[-1],src],work,ok=False)
        finally:
            path.write_text(source)
        diagnostic=re.search(r"^error: (assertion failed|precondition not satisfied|postcondition not satisfied)[^\n]*$",log,re.M)
        if (not status or not diagnostic or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",log)
                or re.search(r"rlimit|timed? ?out|timeout|resource limit|error\[E",log,re.I)):
            raise ValueError(f"missing semantic proof rejection for {name}\n"+log)
        failures[name]={"function":method,"diagnostic":diagnostic[1]}

    return failures


def report(verus,verified,hashes,vectors,failures):
    deps=[Path(__file__),BASE_AUTHORITY,HERE/"check_executable_observer.py",HERE/"check_flight_history.py",
          *sorted(HERE.glob("source_transport_handoff*.rs")),ROOT/"tee/Cargo.lock",ROOT/"tee/src/noise.rs",ROOT/"tee/src/memory.rs",
          *sorted(BOUNDARY.rglob("*.rs")),ROOT/"tee/vendor/snow/Cargo.toml",ROOT/"tee/vendor/snow/build.rs",
          *sorted((ROOT/"tee/vendor/snow/src").rglob("*.rs"))]
    return {"strict_production_and_handoff":verified,"primitive_premises":["32-byte public key on honest 32-byte seed",
                "32-byte SHA-256 output","DH symmetry on honest public keys, including failure",
                "same-key, zero-nonce, same-AD AEAD round trip on supported plaintexts"],
            "runtime":vectors,"semantic_mutations":failures,"staged_sha256":hashes,
            "input_sha256":{str(p.resolve().relative_to(ROOT)):sha(p) for p in deps},
            "verus_sha256":{name:sha(verus.parent/name) for name in ("verus","rust_verify","vstd.vir","z3")}}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS"))
    parser.add_argument("--cargo",default="cargo")
    parser.add_argument("--rustc",default="rustc")
    args=parser.parse_args()
    if not args.verus:
        parser.error("source scripts/env.sh or supply --verus")
    with tempfile.TemporaryDirectory() as tmp:
        result=verify(Path(tmp),args.verus.resolve(),args.cargo,args.rustc)
    print(json.dumps(result,indent=2,sort_keys=True))
