"""Track approval failure through the production connect and approve bodies with erased ghost state."""
from datetime import datetime, timedelta, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[1] / "tee/boundary/src"
ERASURE = runpy.run_path(str(HERE.parent / "offer-verifier-queries/erasure.py"))
FUNCTION = runpy.run_path(str(HERE.parent / "client-approval-query-origin/overlays.py"))["function"]
REJECT = runpy.run_path(str(HERE / "check_addressed_delivery.py"))["reject_mutations"]


def once(source, old, new):
    if source.count(old) != 1:
        raise ValueError(f"ambiguous approval source anchor {old!r}")
    return source.replace(old, new)


def observed(module, name, parameter, contract, stages):
    original = FUNCTION(module.read_text(), f"pub fn {name}<")
    copy = once(original, f"pub fn {name}<", f"pub fn {name}_observed<")
    extra = ",cut:&mut Ghost<crate::client::ApprovalCut>"
    if name == "connect":
        extra += ",offered:&mut Ghost<Option<Seq<u8>>>,accepted_state:&mut Ghost<Option<client::Accepted<P::Handshake>>>"
    copy = once(copy, parameter + ")", parameter + extra + ")")
    copy = once(copy, "\n{", contract + "\n{")
    for anchor, stage in stages:
        copy = once(copy, anchor, "    proof {*cut=Ghost(crate::client::ApprovalCut::" + stage + ");}\n" + anchor)
    if name == "connect":
        copy = once(copy, "    let ghost base=", "    proof {*offered=Ghost(None); *accepted_state=Ghost(None);}" + "\n    let ghost base=")
        copy = once(copy, "    let mut first=", """    proof {
        assert(io.received()==old(io).received()+frame(encoded));
        *offered=Ghost(Some(encoded));
    }
    let mut first=""")
        copy = once(copy, "    match accepted.finish", """    proof {
        let pre=old(io).received()+frame(encoded);
        complete_reply_frame(second@.take(length as int));
        assert(io.received().skip(pre.len() as int) =~= frame(second@.take(length as int)));
        assert(io.received().skip(pre.len() as int).skip(4) =~= second@.take(length as int));
    }
    match accepted.finish""")
        copy = once(copy, "    proof { client::accepted_binding", "    proof {*accepted_state=Ghost(Some(accepted));}\n    proof { client::accepted_binding")
        copy = once(copy, "client::approve(primitives,expected,nonce,&offer_buffer[..length],&mut first)",
                    "client::approve_observed(primitives,expected,nonce,&offer_buffer[..length],&mut first,cut)")
    if name == "approve":
        copy = once(copy, "    let result = policy::check",
                    "    proof {assert(P::authenticated(encoded@.skip(176),claims));}\n    let result = policy::check")
        copy = once(copy, "    if result.is_err()", """    proof {
        assert(preimage::deployment_input(&offer.deployment) =~= preimage::DEPLOYMENT@ + encoded@.subrange(36,164));
        assert(binding==wire_binding::<P>(encoded@,nonce));
        deployment_agreement(encoded@,offer,expected);
        assert(result.is_ok()==wire_allows::<P>(encoded@,expected,nonce,claims));
        assert(policy_outcome::<P>(encoded@,expected,nonce,result.is_ok()));
    }
    if result.is_err()""")
        copy = once(copy, "    let state = match primitives.build", """    proof {
        assert(P::authenticated(encoded@.skip(176),claims) && claims.binding==binding);
    }
    let state = match primitives.build""")
    body = ERASURE["body"]
    tokens = ERASURE["erase"](body(copy, name + "_observed"))
    if name == "connect":
        ERASURE["replace_tokens"](tokens, "client::approve_observed", "client::approve")
        ERASURE["replace_tokens"](tokens, "&mut first,cut)", "&mut first)")
    deployed = {"approve": "c567a3a8080d77d44f74714b541f46ce1bb5806cf24c8900d8cd609ebf3fe428",
                "connect": "4f4c3e644e7fe4d03baee0201def796a7927bae878b934dcfcce75b28f2f0ba6"}
    if sha256(" ".join(tokens).encode()).hexdigest() != deployed[name]:
        raise ValueError(f"different executable {name} body from the two pinned V3 builds")
    if tokens != ERASURE["erase"](body(original, name)):
        raise ValueError(f"changed executable body of {name}")
    with module.open("a") as out:
        out.write("\nverus! {\n" + copy + "\n}\n")


def check_date_vectors(work, dependencies=()):
    binary = work / "certificate-clock-vectors"
    subprocess.run([os.environ["ZDR_VERUS"], "--edition=2021", "--compile", *dependencies, "--import",
                    f"date_boundary={work}/dates.vir", "--extern", f"date_boundary={work}/libdate_boundary.rlib",
                    HERE / "certificate_clock_vectors.rs", "-o", binary], check=True)
    seconds = positions = receipts = 0
    for profile, count in (("preloaded-input", 10), ("early-cutoff", 6), ("sampled-clock", 2)):
        frames = sorted(HERE.glob(f"{profile}-*-fixture/public-frames.bin"))
        assert len(frames) == count
        for path in frames:
            finished = json.loads(path.with_name("result.json").read_bytes())["finished_utc"]
            at = datetime.fromisoformat(finished).astimezone(timezone.utc)
            output = subprocess.check_output([binary, str(int(at.timestamp())), at.strftime("%y%m%d%H%M%SZ"),
                                              (at + timedelta(seconds=1)).strftime("%y%m%d%H%M%SZ")],
                                             input=path.read_bytes())
            tested, certs, receipt = map(int, output.split())
            receipts += receipt
            seconds += tested
            positions += certs
    assert receipts == 6
    print(f"{receipts} archived exchanges checked at every response read and receipt write prefix")
    print(f"18 offers: {seconds} singleton seconds and {positions} individual certificate positions checked")


def check(work, boundary=None, dependencies=()):
    lib = work / "lib.rs"
    shutil.copytree(SOURCE, work, dirs_exist_ok=True)
    if boundary is not None:
        shutil.copyfile(boundary / "src/records.rs", work / "records.rs")
    path = work / "attestation_path.rs"
    stage_dates = runpy.run_path(str(HERE / "stage_certificate_dates.py"))["stage"]
    path_source = stage_dates(path.read_text(), once, FUNCTION, ERASURE["erase"])
    for name, contract in (
        ("scalar_bytes", """forall|t:der::Tlv,b:Seq<u8>| t.start==at && #[trigger] scalar(bytes@,t,b) ==>
            (result matches Some((other,s)) && t==other && s@==b),"""),
        ("certificate_signature", """forall|s:Seq<u8>| #[trigger] signature_bytes(bytes@,*c,s) ==>
            (out matches Some(b) && b@==s),"""),
    ):
        original = FUNCTION(path_source, f"fn {name}(")
        path_source = once(path_source, original, once(original, "\n{", "\n        " + contract + "\n{"))
    path.write_text(path_source + (HERE / "public_certificate_dates.rs").read_text()
                    + (HERE / "public_certificate_key.rs").read_text() + (HERE / "public_certificate_signature.rs").read_text())
    encoder = work / "preimage.rs"
    stage = runpy.run_path(str(HERE.parent / "padded-profile-binding/stage.py"))["stage_preimage"]
    encoder.write_text(once(stage(encoder.read_text()), "config/padded-v1", "config/hidden-v3"))
    if sha256(encoder.read_bytes()).hexdigest() != "ba47c4526dc712527bb9ba5ea38bf2679474b155cac393cf6815f78a8d4aa2e4":
        raise ValueError("different preimage encoder from the two pinned V3 client builds")
    document = work / "attestation_document.rs"
    # Expose the correspondence already proved by decode's final loop.
    complete = "(exists|first:int,es:Seq<Entry>| document(bytes@,first,es)) ==> result is Some,"
    decoder = FUNCTION(document.read_text(), "pub fn decode(")
    stronger = once(decoder, complete, complete + """
        forall|f:int,es:Seq<Entry>| #[trigger] document(bytes@,f,es) ==>
            match result {Some(d)=>same_entries(d.entries@,es),None=>false},""")
    document.write_text(once(document.read_text(), decoder, stronger) + (HERE / "public_report_data.rs").read_text()
                        + (HERE / "public_pcr_fields.rs").read_text() + (HERE / "public_path_inputs.rs").read_text())
    noise = work / "noise_nk.rs"
    source = once(noise.read_text(), "ok ==> write_relation::<P>(old(state)",
                  "ok ==> P::public_model(secret.view()).len()==32,\n        ok ==> write_relation::<P>(old(state)")
    source = once(source, "&& i.first()==final(first)@", """&& i.ephemeral().len()==32
        && P::public_model(i.ephemeral()).len()==32 && i.first()==final(first)@""")
    source = once(source, "i.session()==self.session {1}", """i.session()==self.session && i.ephemeral().len()==32 && P::public_model(i.ephemeral()).len()==32
                && write_relation::<P>(protocol_model(),P::sha(P::sha(protocol_model()+self.session.binding@)+self.session.key@),
                    i.ephemeral(),self.session.key@,i.first(),i.chaining(),i.transcript_hash()) {1}""")
    noise.write_text(source + (HERE / "approved_noise_flight.rs").read_text())
    runpy.run_path(str(HERE / "stage_noise_reply.py"))["stage"](work, once)
    client = work / "client.rs"
    # Preserve the authority on which verification ran across the generic
    # client boundary. Only erased contracts are added to the pinned adapter.
    adapter_path = work / "nitro_client.rs"
    adapter = once(adapter_path.read_text(), "    open spec fn authenticated(bytes:", """
    open spec fn evidence_possible(&self,b:Seq<u8>)->bool {
        !crate::public_nitro_structure::ruled_out(&self.authority,b)
    }
    open spec fn authenticated(bytes:""")
    adapter_path.write_text(once(adapter, "Some(c)=>authenticated::<A>(bytes@,c),None=>true",
                                 "Some(c)=>authenticated::<A>(bytes@,c) && "
                                 "!crate::public_nitro_structure::ruled_out(a,bytes@),None=>true"))
    trait_source = once(client.read_text(), "    spec fn authenticated(evidence:",
                        "    spec fn evidence_possible(&self,b:Seq<u8>)->bool;\n    spec fn authenticated(evidence:")
    trait_source = once(trait_source, "ensures approval_matches::<P>(expected,encoded,nonce,result.approval()),",
                        "ensures result.first()==first, approval_matches::<P>(expected,encoded,nonce,result.approval()),")
    trait_source = once(trait_source, "c.transport().transcript()==seq![self.first(),second@],",
                        "second.len()==48 && c.transport().transcript()==seq![self.first(),second@],")
    client.write_text(once(trait_source, "Some(c) => Self::authenticated(evidence@, c), None => true",
                           "Some(c) => Self::authenticated(evidence@, c) && old(self).evidence_possible(evidence@), None => true"))
    with client.open("a") as out:
        out.write("\nverus! { pub enum ApprovalCut { AwaitOffer, Decode, Limits, Configuration, "
                  "Evidence, Policy, Build, Initiate, Approved } }\n")
        out.write((HERE / "approval_public_offer.rs").read_text())
    observed(client, "approve", "first: &mut [u8;48]", """
        !(final(cut)@ is AwaitOffer),
        (final(cut)@ is Policy || final(cut)@ is Build || final(cut)@ is Initiate || final(cut)@ is Approved)
            ==> old(primitives).evidence_possible(encoded@.skip(176)),
        public_approval_cut::<P>(encoded@,expected,nonce,final(cut)@),
        (result is Some) == (final(cut)@ is Approved),
        !(final(cut)@ is Initiate || final(cut)@ is Approved) ==> final(first)@==old(first)@,""",
             [("    let offer = match", "Decode"), ("    if !offer::valid_limits", "Limits"),
              ("    let config_input =", "Configuration"), ("    let claims = match", "Evidence"),
              ("    let result = policy::check", "Policy"), ("    let state = match primitives.build", "Build"),
              ("    let state = match handshake::initiate", "Initiate"), ("    Some(Accepted {", "Approved")])
    effects = work / "effects.rs"
    observed(effects, "connect", "offer_buffer:&mut[u8]", """
        (final(cut)@ is AwaitOffer) == (final(offered)@ is None),
        final(offered)@ matches Some(wire) ==> (
            crate::client::public_approval_cut::<P>(wire,expected,nonce,final(cut)@)
            && ((final(cut)@ is Policy || final(cut)@ is Build || final(cut)@ is Initiate || final(cut)@ is Approved)
                ==> old(primitives).evidence_possible(wire.skip(176)))
            && 0<wire.len()<=16560 && wire==final(offer_buffer)@.take(wire.len() as int)
            && (!(final(cut)@ is Approved) ==> final(io).received()==old(io).received()+frame(wire))),
        (final(cut)@ is Approved) == (report.events@.len()==2),
        report.result is Ok ==> final(cut)@ is Approved,
        (final(accepted_state)@ is Some) == (final(cut)@ is Approved),
        final(accepted_state)@ matches Some(a) ==> (final(offered)@ matches Some(wire)
            && client::accepted::<P>(expected,wire,nonce,a,report.events@[1].bytes())
            && { let before=old(io).received()+frame(wire);
                let tail=final(io).received().skip(before.len() as int);
                let reply=tail.skip(4);
                &&& (report.result matches Ok(c) ==> P::Handshake::transport_fresh(c.transport()))
                &&& (report.result matches Ok(c) ==> P::Handshake::transport_keys(c.transport())==a.state().reply_keys(reply))
                &&& ((report.result==Err(Error::Io))==short_reply(tail))
                &&& (report.result is Ok || report.result==Err(Error::Io) || report.result==Err(Error::Protocol))
                &&& P::Handshake::complete_client_finish() && tail.len()==52 ==> (
                    (report.result is Ok || report.result==Err(Error::Protocol))
                    && ((report.result is Ok)==(a.state().accepts(reply) && a.state().payload_length(reply)==0)))
            }),
        final(cut)@ is Approved ==> (final(offered)@ matches Some(wire) && {
            let first = report.events@[1].bytes();
            let sent = old(io).observed()+frame(nonce@);
            let received = old(io).received()+frame(wire);
            &&& exists|a:client::Accepted<P::Handshake>| client::accepted::<P>(expected,wire,nonce,a,first)
            &&& (report.result matches Ok(c) ==> (
                client::approval_matches::<P>(expected,wire,nonce,c.approval())
                && c.transport().transcript()[0]==first && c.transport().transcript()[1].len()==48
                && final(io).received()==received+frame(c.transport().transcript()[1])))
            &&& (final(io).received()!=received ==> exists|suffix:Seq<u8>,buf:Seq<u8>,r:Result<usize,Error>|
                final(io).received()==received+suffix && buf.len()==48 && #[trigger] frame_read(r,suffix,buf,48)
                && match r {
                    Err(e)=>report.result==Err(e),
                    Ok(n)=> (report.result is Ok || report.result==Err(Error::Protocol))
                        && (n!=48 ==> report.result==Err(Error::Protocol)),
                })
            &&& extension(sent,final(io).observed(),frame(first))
            &&& (final(io).received()!=received || report.result is Ok ==>
                    final(io).observed()==sent+frame(first))
        }),
        !(final(cut)@ is AwaitOffer || final(cut)@ is Approved) ==> (
            report.result matches Err(Error::Protocol)
            && report.events@.len()==1 && final(io).observed()==old(io).observed()+frame(nonce@)
            && exists|n:int| 0<n<=16560 && n<=final(offer_buffer)@.len()
                && final(io).received()==old(io).received()+frame(#[trigger] final(offer_buffer)@.take(n))),""",
             [("    let ghost base=", "AwaitOffer")])
    with effects.open("a") as out:
        out.write((HERE / "public_offer_connection.rs").read_text())
    shutil.copyfile(HERE / "public_nitro_structure.rs", work / "public_nitro_structure.rs")
    clock = (HERE / "public_trust_clock.rs").read_text()
    adapter = (work / "nitro_client.rs").read_text()
    if ERASURE["erase"](ERASURE["body"](clock, "verify_trust_observed")) != ERASURE["erase"](
            ERASURE["body"](adapter, "verify_claims")):
        raise ValueError("clock observation changed the deployed evidence call")
    with (work / "public_nitro_structure.rs").open("a") as out:
        out.write(clock)
        out.write((HERE / "public_chain_names.rs").read_text())
        out.write((HERE / "public_leaf_signature.rs").read_text())
        out.write((HERE / "public_certificate_links.rs").read_text())
    with lib.open("a") as out:
        out.write("\npub mod public_nitro_structure;\n")
    with (work / "p384_signature.rs").open("a") as out:
        out.write("""\nverus! {
pub fn valid_representation(s:&[u8])->(ok:bool) ensures ok==valid(s@) {
    match components(s) {Some((r,t))=>in_range(r) && in_range(t),None=>false}
}
}\n""")
    runpy.run_path(str(HERE / "stage_request_keys.py"))["stage"](work, once, boundary)
    runpy.run_path(str(HERE / "stage_response_keys.py"))["stage"](work, once, ERASURE)
    runpy.run_path(str(HERE / "stage_receipt_cursor.py"))["stage"](work, once)
    if boundary is not None:
        unpack = (HERE / "uniform_unpack.rs").read_text()
        if (work / "operations.rs").read_text().count(unpack) != 1:
            raise ValueError("response proof strengthening changed the candidate unpacker")
    flags = [os.environ["ZDR_VERUS"], "--crate-type", "lib", "--triggers-mode", "silent", "--rlimit", "60", *dependencies]
    subprocess.run([*flags, "--no-cheating", "--compile", "--crate-name", "date_boundary",
                    "--export", work / "dates.vir", "-o", work / "libdate_boundary.rlib", lib], cwd=work, check=True)
    check_date_vectors(work, dependencies)
    REJECT(lib, flags, work / "receipt.rs", "confirm",
           (("confined_boundary::same_digest(&received,&digest)",
             "confined_boundary::same_digest(&received,&digest) && false"),))
    REJECT(lib, flags, effects, "write_frame",
           (("if !io.flush() { return Err(Error::Io); }\n    Ok(())",
             "if !io.flush() { return Err(Error::Io); }\n    Err(Error::Io)"),
            ("I::complete_by_count() && 0<bytes.len()<=maximum", "0<bytes.len()<=maximum")))
    REJECT(lib, flags, client, "approve_observed",
           (("ApprovalCut::Evidence);", "ApprovalCut::Approved);"),
            ("(cut is Limits) == (offer::valid(bytes) && !public_limits(bytes))",
             "(cut is Limits) == !public_limits(bytes)"),
            ("bytes.subrange(132,164) == P::digest", "bytes.subrange(100,132) == P::digest")))
    REJECT(lib, flags, effects, "connect_observed",
           (("old(io).observed()+frame(nonce@)\n            && exists", "old(io).observed()\n            && exists"),
            ("(final(cut)@ is Approved) == (report.events@.len()==2)", "(final(cut)@ is Approved) == (report.events@.len()==1)"),
            ("final(io).received()!=received || report.result is Ok", "true")))
    REJECT(lib, flags, effects, "connect_noise_first",
           (("progress<=36 ==> final(io).observed()", "progress<=37 ==> final(io).observed()"),
            ("(tail.len()==52 &&\n                crate::noise_nk::reply_valid",
             "(tail.len()==52 ||\n                crate::noise_nk::reply_valid")))
    REJECT(lib, flags, effects, "read_noise_response",
           (("(out is Delivered)==(final(attempt)@==Some(true))", "(out is Delivered)==(final(attempt)@ is Some)"),))
    REJECT(lib, flags, effects, "send_noise_request",
           (("let key=crate::noise_nk::client_keys::<P>(inputs.0,inputs.1,inputs.2).0;",
             "let key=crate::noise_nk::client_keys::<P>(inputs.0,inputs.1,inputs.2).1;"),))
    REJECT(lib, flags, effects, "connect_public",
           (("==> (client::publicly_rejected::<P>(wire,expected) ==> (", "==> (true ==> ("),))

    REJECT(lib, flags, work / "public_nitro_structure.rs", "check",
           (("if doc::parse(e.payload).is_none() {return false;}",
             "if doc::parse(e.payload).is_none() {return true;}"),
            ("crate::p384_signature::valid_representation(e.signature)", "true")))

    REJECT(lib, flags, work / "public_nitro_structure.rs", "fresh_in",
           (("let hit=t<=hi &&", "let hit=t<hi &&"),), expected="assertion failed")
    REJECT(lib, flags, work / "public_nitro_structure.rs", "names_match",
           (("let ok=doc::equal(subject,issuer);", "let ok=doc::equal(subject,subject);"),),
           expected="assertion failed")
    REJECT(lib, flags, document, "public_pcrs",
           (("    Some(v.pcrs)", "    Some([v.pcrs[1],v.pcrs[0],v.pcrs[2]])"),))
    REJECT(lib, flags, work / "public_nitro_structure.rs", "binding_matches",
           (("crate::same_digest(&data,&expected)", "crate::same_digest(&data,&data)"),), expected="assertion failed")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        check(Path(temp))
