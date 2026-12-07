"""Check the executable session handoff and the inherited lower caller routes."""
import hashlib
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ERASE = runpy.run_path(str(PROOF / "online-signing-adapter/binding.py"))
body, erase, tokens = (ERASE[name] for name in ("body", "erase", "token"))


def substitute(source, old, new, count):
    old, new = tokens(old), tokens(new)
    at = [i for i in range(len(source)) if source[i:i+len(old)] == old]
    if len(at) != count:
        raise ValueError("different erased use of " + " ".join(old))
    for i in reversed(at):
        source[i:i+len(old)] = new


def check(lib):
    staged = lib.parent
    compare = ERASE["compare"]
    out = {}
    expected = json.loads((PROOF / "monitored-signing-callback/evidence.json").read_bytes())
    lower = runpy.run_path(str(PROOF / "monitored-signing-callback/binding.py"))["check"](lib)
    # The source stage stamps the original clock in a cfg(verus_keep_ghost)
    # field of the same Claims. It is erased from the ordinary Rust build.
    text = (staged / "nitro_client.rs").read_text()
    text = text.replace("#[cfg(verus_keep_ghost)] verification_second:Ghost(now),","")
    original = erase(body(text,"verify_claims_at_monitored"))
    normalized = [t.removesuffix("_monitored") + "_online" if t.endswith("_monitored") else t for t in original]
    lower["nitro_client::verify_claims_at"] = hashlib.sha256("\n".join(normalized).encode()).hexdigest()
    if lower != expected["source_binding_sha256"]:
        raise ValueError("different instrumented verifier/token handoff from #366")

    effects = (staged / "effects.rs").read_text()
    original = erase(body(effects, "connect"))
    observed = erase(body(effects, "connect_monitored"))
    substitute(original,"ClientTransport<P>","ClientTransport<Attested<A,N>>",2)
    substitute(original,"client::approve(primitives,expected,nonce,&offer_buffer[..length],&mut first)",
               "client::approve_monitored(primitives,expected,nonce,&offer_buffer[..length],&mut first,log,time,port)",1)
    compare("effects::connect_monitored",original,observed,out)
    # Ensure the exact Accepted is consumed by the native-shaped second flight.
    ERASE["route"](body(effects,"connect_monitored"),"accepted.finish",1)
    session = (staged / "attested_client_session.rs").read_text()
    monitored = (staged / "monitored_client_session.rs").read_text()
    for name, old, new in [
        ("connect","effects::connect(io,&mut engines,expected,nonce,offered)",
         "effects::connect_monitored(io,&mut engines,expected,nonce,offered,log,time,port)"),
        ("authorize","connect(authority,noise,io,raw,nonce,offered)",
         "connect(authority,noise,io,raw,nonce,offered,log,time,port)"),
    ]:
        expected = erase(body(session,name))
        substitute(expected,old,new,1)
        compare("monitored_client_session::"+name,expected,erase(body(monitored,name)),out)
    compare("Authorized::into_body",erase(body(session,"into_body",True)),
            erase(body(monitored,"into_body",True)),out)
    return {**lower, **out}
