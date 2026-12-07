"""Compose the session and monitor stages, then specialize the actual connect call."""
import hashlib
import json
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SESSION = ROOT / "proof/attested-client-session"
MONITOR = ROOT / "proof/monitored-signing-callback"
COMMON = ROOT / "proof/offer-qualification"
PARENTS = {
    "proof/attested-client-session/evidence.json": "56e248d91a24da4afd07a21d0522f7d3a3672d44babc4bfb23f06abc335a36a6",
    "proof/monitored-signing-callback/evidence.json": "3b17dd7d0c9a9e7c34da0d69d84e2633ef49e2a36fb77c914ba6f5c2dadf4198",
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def once(s, old, new, count=1):
    if s.count(old) != count:
        raise ValueError("different source site: " + old)
    return s.replace(old, new)


def harvest(directory, work, field=None):
    lib = runpy.run_path(str(directory / "check.py"))["stage"](work)
    files = {p.relative_to(lib.parent): p.read_bytes() for p in lib.parent.rglob("*.rs")}
    if field:
        receipt = json.loads((directory / "evidence.json").read_bytes())
        for name, expected in receipt[field].items():
            if hashlib.sha256(files[Path(name)]).hexdigest() != expected:
                raise ValueError("different parent module " + name)
    return files


def joined(base, monitor, session):
    tree = {}
    for file in sorted(base.keys() | session.keys() | monitor.keys()):
        b, m, s = base.get(file), monitor.get(file), session.get(file)
        if b is not None and (m is None or s is None):
            raise ValueError("parent removed " + str(file))
        if m == s or s == b:
            tree[file] = m
        elif m == b:
            tree[file] = s
        elif file.name == "lib.rs" and m.startswith(b) and s.startswith(b):
            exports = rb'(?:pub mod (\w+);|include!\("(\w+)\.rs"\);)'
            names = [a or c for a,c in re.findall(exports, m[len(b):] + s[len(b):])]
            if len(names) != len(set(names)):
                raise ValueError("conflicting session and monitor registrations")
            tree[file] = m + s[len(b):]
        elif file.name == "attestation_path.rs" and m.startswith(s):
            tree[file] = m
        elif file.name in {"client.rs","nitro_client.rs","offer_qualification.rs"} and m.startswith(b):
            tree[file] = s + m[len(b):]
        else:
            raise ValueError("incompatible dual edit " + str(file))
    return tree


def carry_clock(root):
    p = root / "nitro_client.rs"
    text = p.read_text()
    start = text.index("pub fn verify_claims_at_observed")
    before, after = text[:start], text[start:]
    after = once(after, "let claims=client::Claims {platform:", "let claims=client::Claims {#[cfg(verus_keep_ghost)] verification_second:Ghost(now),platform:", 3)
    after = once(after, "result matches Some(c) ==> origin::from_claims(a,root@,bytes@,now",
                 "result matches Some(c) ==> c.verification_second@==now && origin::from_claims(a,root@,bytes@,now", 3)
    after = once(after, "result matches Some(c) ==> a.clock_result(final(time)@)",
                 "result matches Some(c) ==> c.verification_second@==final(time)@ && a.clock_result(final(time)@)", 3)
    after = once(after, "result matches Some(c) ==> old(self).authority.clock_result(final(time)@)",
                 "result matches Some(c) ==> c.verification_second@==final(time)@ && old(self).authority.clock_result(final(time)@)", 3)
    after = once(after, "a.clock_result(t) && #[trigger]", "t==c.verification_second@ && a.clock_result(t) && #[trigger]", 3)
    after = once(after, "old(self).authority.clock_result(t) &&", "t==c.verification_second@ && old(self).authority.clock_result(t) &&", 3)
    p.write_text(before + after)
    p = root / "client.rs"
    text = once(p.read_text(), "result matches Some(r) ==> origin::approved::<A,N>",
                "result matches Some(r) ==> r.approval().claims.verification_second@==final(time)@ && origin::approved::<A,N>", 3)
    p.write_text(text)


def monitored_connect(root):
    p = root / "effects.rs"
    text = p.read_text()
    connect = text[text.index("pub fn connect<I:Io,"):text.index("pub trait Hash {")]
    connect = once(connect, "connect<I:Io,P:client::Primitives>(io:&mut I,primitives:&mut P,",
                   "connect_monitored<I:Io,A:Authority,N:Initiator,K:online::Normalizer,O:online::RawOracle>(io:&mut I,primitives:&mut Attested<A,N>,")
    connect = once(connect, "offer_buffer:&mut[u8])", "offer_buffer:&mut[u8],log:&mut Ghost<Seq<q::Query>>,time:&mut Ghost<u64>,port:&mut audit::Port<K,O>)")
    connect = connect.replace("ClientTransport<P>", "ClientTransport<Attested<A,N>>").replace("P::Handshake", "N::Handshake").replace("::<P>", "::<Attested<A,N>>")
    connect = once(connect, "    ensures permitted_trace", """    requires old(port).joined(old(log)@),old(log)@.len()==0,online::aligned::<A,K,O>(&old(primitives).authority),
    ensures final(port).joined(final(log)@),final(port).base==old(port).base,final(port).anchor==old(port).anchor,
        permitted_trace""")
    site = "&& old(primitives).at_call(final(offer_buffer)@.take(n).skip(176),c.approval().claims)"
    connect = once(connect, site, site + """
            && c.approval().claims.verification_second@==final(time)@
            && origin::approved::<A,N>(&old(primitives).authority,expected,final(offer_buffer)@.take(n),nonce,c.approval(),final(time)@,final(log)@)""")
    connect = once(connect, "client::approve(primitives,expected,nonce,&offer_buffer[..length],&mut first)",
                   "client::approve_monitored(primitives,expected,nonce,&offer_buffer[..length],&mut first,log,time,port)")
    extra = """use crate::{nitro_client::{Attested,Authority,Initiator},client::Primitives,
    online_signing_adapter as online, monitored_signing_callback as audit,offer_verifier_queries as q};
#[cfg(verus_keep_ghost)]
use crate::client_approval_query_origin as origin;
verus! {
"""
    p.write_text(text + "\n" + extra + connect + "}\n")


def session_article(root):
    parent = (root / "attested_client_session.rs").read_text()
    (root / "attested_client_session.rs").write_text(once(parent, "proof fn signed_session<", "pub proof fn signed_session<"))
    article = parent[parent.index("struct Connected<"):]
    article = once(article, "fn connect<A:Authority,N:Initiator,I:Io>", "fn connect<A:Authority,N:Initiator,I:Io,K:online::Normalizer,O:online::RawOracle>")
    article = once(article, "authorize<'a,A:Authority,N:Initiator,I:Io,D:Hash>", "authorize<'a,A:Authority,N:Initiator,I:Io,D:Hash,K:online::Normalizer,O:online::RawOracle>")
    arguments = ",log:&mut Ghost<Seq<q::Query>>,time:&mut Ghost<u64>,port:&mut audit::Port<K,O>"
    article = once(article, "offered:&mut[u8])", "offered:&mut[u8]" + arguments + ")")
    article = once(article, "plain:&'a mut[u8])", "plain:&'a mut[u8]" + arguments + ")")
    article = once(article, "    requires A::trust_root()==AWS@,", """    requires A::trust_root()==AWS@,old(port).joined(old(log)@),old(log)@.len()==0,online::aligned::<A,K,O>(&authority),""", 2)
    article = once(article, "    ensures r matches", """    ensures final(port).joined(final(log)@),final(port).base==old(port).base,final(port).anchor==old(port).anchor,
        r matches""", 2)
    article = once(article, "&&& authentic::<A,N>(c.source@,raw@,nonce)", """&&& authentic::<A,N>(c.source@,raw@,nonce)
        &&& session_approval::<A,N>(c.source@,nonce,final(time)@,final(log)@)""")
    article = once(article, "effects::connect(io,&mut engines,expected,nonce,offered)",
                   "effects::connect_monitored(io,&mut engines,expected,nonce,offered,log,time,port)")
    article = once(article, "&& init.at_call(offered@.take(n).skip(176),a.claims)", """&& init.at_call(offered@.take(n).skip(176),a.claims)
        && origin::approved::<A,N>(&authority,expected,offered@.take(n),nonce,a,time@,log@)""")
    article = once(article, "&& v.history().origin.authority==authority", """&& v.history().origin.authority==authority
        && session_approval::<A,N>(v.history().origin,nonce,final(time)@,final(log)@)""")
    article = once(article, "connect(authority,noise,io,raw,nonce,offered)?", "connect(authority,noise,io,raw,nonce,offered,log,time,port)?")
    article = once(article, "r matches Some(c) ==> {", """r is None ==> handshake_prefix(old(io).observed(),final(io).observed(),nonce),
        r matches Some(c) ==> {""")
    article = once(article, "let decoded=packed::unpack(&authority,raw)?;", """proof { unchanged(io.observed(),nonce); }
    let decoded=packed::unpack(&authority,raw)?;""")
    article = once(article, "    let Ok(session)=connected.result", """    proof {handshake_writes(old(io).observed(),io.observed(),nonce,connected.events@);}
    let Ok(session)=connected.result""")
    article = once(article, "r matches Some(v) ==> delivered", """returning_writes::<A,N,D>(&authority,raw@,nonce,body@,final(time)@,final(log)@,old(io).observed(),final(io).observed()),
        r matches Some(v) ==> delivered""")
    article = once(article, "if body.len()>limit as usize {return None;}", """if body.len()>limit as usize {
        proof {
            let es=Seq::<effects::Emission<Channel<A,N>>>::empty();
            assert(tx+effects::framed(es).take(0) =~= tx);
            assert(after_approval::<A,N,D>(origin,send,es,&authority,raw@,nonce,body@,time@,log@,old(io).observed(),io.observed()));
        }
        return None;
    }""")
    site = "    let Ok((code,n))=answer.result"
    article = once(article, site, """    proof {
        let es=answer.events@;
        if es.len()>0 {
            let plain=es[0]->Encrypted_plaintext;
            assert(plain.skip(9) =~= plain.subrange(9,plain.len() as int));
        }
        if es.len()==2 {
            let (n,peer)=choose|n:int,peer:Channel<A,N>| 26<=n<=incoming@.len()
                && io.received()==rx+effects::frame(incoming@.take(n))
                && peer.session()==send.session() && peer.transcript()==send.transcript()
                && peer.incoming(incoming@.take(n))==Some(plain@.take(n-16))
                && records::response_valid(plain@.take(n-16),ID@,a.max_response as usize)
                && es[1].bytes()==D::digest(incoming@.take(n))@;
            let wire=incoming@.take(n);let reply=plain@.take(n-16);
            assert(peer.incoming(wire)==Some(reply) && es[1].bytes()==D::digest(wire)@);
        }
        assert(after_approval::<A,N,D>(origin,send,es,&authority,raw@,nonce,body@,time@,log@,old(io).observed(),io.observed()));
    }
""" + site)
    (root / "monitored_client_session.rs").write_text(
        (HERE / "session.rs").read_text() + (HERE / "failure.rs").read_text() + article
    )


def stage(work):
    for name, expected in PARENTS.items():
        if sha(ROOT/name) != expected:
            raise ValueError("different proof parent " + name)
    work.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=work) as temp:
        s = Path(temp)
        tree = joined(harvest(COMMON,s/"base"), harvest(MONITOR,s/"monitor","staged_modules_sha256"),
                      harvest(SESSION,s/"session","staged_boundary_sha256"))
    root = work / "boundary"
    root.mkdir()
    for file, data in tree.items():
        (root/file).parent.mkdir(parents=True,exist_ok=True)
        (root/file).write_bytes(data)
    carry_clock(root)
    monitored_connect(root)
    session_article(root)
    lib = root / "lib.rs"
    with lib.open("a") as out:
        out.write("\npub mod monitored_client_session;\n")
    return lib
