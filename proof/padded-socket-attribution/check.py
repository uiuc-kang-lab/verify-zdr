"""Verify attribution on the staged socket-owning handshake constructors."""
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
parent = runpy.run_path(str(HERE.parent / "padded-socket-enrollment/check.py"))


def pending_writer(once):
    effects = (HERE.parents[1] / "tee/boundary/src/effects.rs").read_text()
    writer = "pub fn write_frame" + effects.split("pub fn write_frame", 1)[1].split("/// Append one approved", 1)[0].rstrip()
    writer = once(writer, "pub fn write_frame", "fn observed_frame")
    writer = once(writer, "maximum:usize)", "maximum:usize,Ghost(rule):Ghost<spec_fn(Seq<u8>)->bool>)")
    writer = once(writer, "    ensures", """    requires forall|k:int| 0<=k<=frame(bytes@).len() ==>
        #[trigger] rule(old(io).observed()+frame(bytes@).take(k)),
    ensures""")
    sites = [("if !io.write_all(&header)", "header@", "Header"),
             ("let body_ok=io.write_all(bytes)", "bytes@", "Payload"),
             ("if !io.flush()", "Seq::empty()", "Flush")]
    if writer.count("io.write_all(") + writer.count("io.flush(") != len(sites):
        raise ValueError("unclassified blocking call in frame writer")
    for call, operand, site in sites:
        check = f"proof {{ at_write_site(before,bytes@,io.observed(),{operand},WriteSite::{site},rule); }}"
        if site == "Flush":
            check = "proof { assert((before+header@)+bytes@ =~= before+full); }\n    " + check
        writer = once(writer, "    " + call, "    " + check + "\n    " + call)
    reader = "pub fn read_frame" + effects.split("pub fn read_frame", 1)[1].split("pub fn write_frame", 1)[0].rstrip()
    reader = once(reader, "pub fn read_frame", "fn observed_read")
    reader = once(reader, "maximum:usize)", "maximum:usize,Ghost(rule):Ghost<spec_fn(Seq<u8>,Seq<u8>)->bool>)")
    obligation = "forall|ins:Seq<u8>| #[trigger] rule(ins,io.observed())"
    reader = once(reader, "    ensures", "    requires " + obligation.replace("io.observed()", "old(io).observed()") + ",\n    ensures")
    if reader.count("io.read_exact(") != 2:
        raise ValueError("unclassified blocking call in frame reader")
    for call in ("if !io.read_exact(&mut header)", "let ok=io.read_exact(&mut bytes[..n])"):
        reader = once(reader, "    " + call, "    proof { assert(" + obligation + "); }\n    " + call)
    code = once((HERE / "pending.rs").read_text(), "// FRAMED_WRITER", writer)
    return once(code, "// FRAMED_READER", reader)


def verify(exports, work):
    lib, _, _ = parent["exchange"].stage(exports, work)
    module = parent["install"](lib)
    extract = parent["service"].extract()
    once = parent["service"].once
    # Move only the proof projections before the first write. The executable
    # worker statements retain their source order, including all failure exits.
    pos = extract.index("    proof {\n        assert(offer@")
    end = extract.index("    let mut first=", pos)
    projection = extract[pos:end]
    extract = extract[:pos] + extract[end:]
    offer_write = "    if effects::write_frame(io,&offer,max_offer).is_err() {return None;}"
    observe_offer = """    let ghost a=Issue{nonce,session:started.session(),offer:offer@};
    proof {
        assert(issued_for::<P,S>(a,deployment));
        *cut=Ghost(IssueCut::Offered(a));
        assert(effects::frame(offer@).take(effects::frame(offer@).len() as int) =~= effects::frame(offer@));
    }
"""
    extract = once(extract, offer_write, projection + observe_offer + offer_write)
    reply_write = "    if effects::write_frame(io,&second,48).is_err() {return None;}"
    extract = once(extract, reply_write, "    proof { *prepared=Ghost(Some(ready)); *cut=Ghost(IssueCut::Reply(a,first@,second@)); }\n" + reply_write)
    prefix = "    let ghost pi=io.received(); let ghost po=io.observed();\n"
    for field, bound in [("offer", "max_offer"), ("second", "48")]:
        call = f"effects::write_frame(io,&{field},{bound})"
        proof = f"""    let ghost snapshot=cut@;
    let ghost input=io.received();
    let ghost rule=|output:Seq<u8>| cut_bytes::<P,S>(snapshot,deployment,pi,input,po,output);
    proof {{ issue_write_rule::<P,S>(snapshot,deployment,pi,po,input,io.observed(),{field}@); }}
"""
        extract = once(extract, "    if " + call, proof + f"    if observed_frame(io,&{field},{bound},Ghost(rule))")
    for field, width in [("nonce", "32"), ("first", "48")]:
        old = f"effects::read_frame(io,&mut {field},{width})"
        new = f"observed_read(io,&mut {field},{width},Ghost(read_rule))"
        branch = "    if (match " + old
        capture = """    let ghost snapshot=cut@;
    let ghost read_rule=|ins:Seq<u8>,outs:Seq<u8>| cut_bytes::<P,S>(snapshot,deployment,pi,ins,po,outs);
"""
        extract = once(extract, branch, capture + "    if (match " + new)
    extract = prefix + extract
    issuance = once((HERE / "issuance.rs").read_text(), "// OBSERVED_START", extract)
    approved = "&&& p.valid() && w.nonce()==nonce"
    module.write_text(once(module.read_text(), approved, """&&& w.document().len()<=16560
        &&& w.session().key@==w.document().subrange(4,36)
        &&& w.session().binding==C::digest(crate::preimage::binding_input(&nonce,&w.session().key,
            &C::digest(crate::preimage::deployment_input(expected.deployment))))
        """ + approved))
    frontier = HERE.parent / "padded-transfer-frontier/frontier.rs"
    lib.with_name("frontier.rs").write_bytes(frontier.read_bytes())
    with lib.open("a") as out:
        out.write("pub mod frontier;\n")
    pending = pending_writer(once)
    handshake_bridge = HERE.parent / "padded-handshake-origin/bridge.rs"
    with module.open("a") as out:
        out.write((HERE / "attribution.rs").read_text() + issuance + pending + handshake_bridge.read_text())
    flags = [os.environ["ZDR_VERUS"], "--num-threads", "1", "--triggers-mode", "silent",
             "--import", f"confined_boundary={exports}/confined_boundary.vir",
             "--extern", f"confined_boundary={exports}/libconfined_boundary.rlib",
             "--crate-type", "rlib"]
    good = subprocess.run([*flags, "--no-cheating", "--compile", lib], cwd=work, text=True, capture_output=True)
    if good.returncode:
        raise ValueError(good.stderr + good.stdout)
    count = int(re.search(r"(\d+) verified, 0 errors", good.stdout)[1])
    source = module.read_text()
    controls = []
    for function, old, new in [
        ("attribute", "Attribution::Ambiguous(j,index);", "Attribution::Unique(j);"),
        ("attribute", "Some(j) => Attribution::Unique(j)", "Some(j) => Attribution::Missing"),
        ("observed_frame", "WriteSite::Payload,rule);", "WriteSite::Header,rule);"),
        ("client_done_during_reply", "(site is Payload && k==48 || site is Flush)", "(site is Flush)"),
        ("matched_handshake", "client.send_key()==server.receive_key() && client.receive_key()==server.send_key()",
         "client.send_key()==server.send_key() && client.receive_key()==server.receive_key()"),
        ("observe_start", "Ghost(IssueCut::Reply(a,first@,second@))", "Ghost(IssueCut::Offered(a))"),
        ("connected_origin", "effects::prefix(consumed,effects::frame(w.nonce()@)+effects::frame(w.flights()[0])),",
         "true,"),
    ]:
        if source.count(old) != 1:
            raise ValueError(old)
        module.write_text(source.replace(old, new))
        bad = subprocess.run([*flags, "--verify-only-module", "socket_route",
                              "--verify-function", function, lib], cwd=work, text=True, capture_output=True)
        if bad.returncode != 1 or not re.search("error: (postcondition not satisfied|precondition not satisfied|assertion failed)", bad.stderr):
            raise ValueError(bad.stderr + bad.stdout)
        controls.append(new)
    return {"verified":count, "rejected":controls,
            "observed_start_sha256":hashlib.sha256(issuance.encode()).hexdigest(),
            "pending_writer_sha256":hashlib.sha256(pending.encode()).hexdigest(),
            "handshake_bridge_sha256":parent["sha"](handshake_bridge),
            "frontier_sha256":parent["sha"](frontier),
            "attribution_sha256":parent["sha"](HERE / "attribution.rs"),
            "socket_constructors_sha256":parent["sha"](parent["HERE"] / "socket.rs")}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(verify(Path(sys.argv[1]).resolve(), Path(tmp)), indent=2))
