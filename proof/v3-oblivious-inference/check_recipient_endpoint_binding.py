"""Replay recipient transcript framing, native authorization gates and Verus."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DOMAIN = b"fv-zdr/recipient-slots/sender/v1\0"
VECTOR = "1c4b33f2ed5b5f6342dbba1c372339b627357c1c76a3563a72f3fb75942604ef"


def encode(deployment, epoch, challenge, offer, first, second, cipher):
    sizes = tuple(map(len, (deployment, epoch, challenge, first, second, cipher)))
    if sizes != (32, 32, 32, 48, 48, 4505) or not 0 < len(offer) <= 16560:
        raise ValueError("invalid slot transcript field size")
    return b"".join((DOMAIN, deployment, epoch, challenge, len(offer).to_bytes(4, "big"),
                     offer, first, second, cipher))


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def native(source):
    def routine(name):
        match = re.search(r"^pub fn " + name + r"\(.*?^}", source, re.M | re.S)
        require(match, name)
        return match[0]

    completion = re.findall(r"hash\.update\((.*?)\);", routine("completion_binding"))
    require(completion == [r'b"fv-zdr/recipient-slots/accepted/v1\0"', "challenge", "transaction"],
            "completion digest fields")
    service = routine("service_offer_binding")
    require(re.findall(r"hash\.update\((.*?)\);", service) ==
            [r'b"fv-zdr/recipient-slots/service-offer/v1\0"', "challenge",
             "(offer.len() as u32).to_be_bytes()", "offer"], "service commitment fields")
    require("if !SERVICE_OFFER_SIZES.contains(&offer.len())" in service and
            "177..=12438" in source and "Ok(hash.finalize().into())" in service,
            "service offer extent")
    require(re.findall(r"hash\.update\((.*?)\);", routine("completion_binding_v2")) ==
            [r'b"fv-zdr/recipient-slots/accepted/v2\0"', "challenge", "transaction", "service"],
            "nested completion fields")
    require(".evidence(completion_binding_v2(challenge, transaction, service))" in routine("completion_guest"),
            "signed bound completion")
    body = routine("sender_binding")
    updates = re.findall(r"hash\.update\((.*?)\);", body)
    require(updates == [r'b"fv-zdr/recipient-slots/sender/v1\0"', "deployment", "epoch",
                        "challenge", "(offer.len() as u32).to_be_bytes()", "offer",
                        "first", "second", "cipher"], "transcript digest fields")
    require("if offer.is_empty() || offer.len() > MAX_OFFER_BYTES" in body and
            "Ok(hash.finalize().into())" in body, "offer bound or returned digest")

    def order(name, parts):
        body = "".join(routine(name).split())
        offset = 0
        for part in parts:
            pos = body.find(part, offset)
            require(pos >= 0, part)
            offset = pos + len(part)
        return body

    order("send", [".accept(&offer,recipient_policy,verifier).map_err(|_|invalid())?",
                   "handshake.finish(&second).map_err(|_|invalid())?",
                   "session.request(0,slots).map_err(|_|invalid())?",
                   "sender_binding(&sender_identity.digest(),epoch,&challenge,&offer,&first,&second,cipher,)?",
                   "issuer.evidence(binding).map_err(|_|invalid())?", "stream.write_all(cipher)?",
                   "write_document(stream,&document,MAX_EVIDENCE_BYTES)?"])
    recv = order("receive", ["ServerHandshake::begin(", "handshake.finish(&first).map_err(|_|invalid())?",
                      "sender_binding(&sender_policy.deployment.digest(),epoch,&challenge,&offer,&first,&second,&cipher,)?",
                      "verifier.verify(&document).map_err(|_|invalid())?",
                      "sender_policy.verify(&claims,&sender_policy.deployment,&binding).map_err(|_|invalid())?",
                      "session.handle(&cipher,|request,response|{",
                      "letslots=request.try_into().map_err(|_|ServiceError::Rejected)?;",
                      "accept_slots(slots).map_err(|_|ServiceError::Rejected)?;",
                      "accepted=true;response[0]=ACK;Ok(1)", "if!accepted||receipt.len()!=ACK_BYTES",
                      "stream.write_all(&receipt)?"])
    require(recv.count("accept_slots(") == 1 and recv.count("session.handle(") == 1,
            "single authorized plaintext callback")


def verifier_layout(verifier):
    compact = "".join(verifier.split())
    require(re.findall(r"digest\.update\((.*?)\);", verifier) ==
            [r'b"fv-zdr/recipient-slots/service-offer/v1\0"', "service_challenge",
             "(offer.len() as u32).to_be_bytes()", "offer"], "verifier service input")
    require(re.findall(r"transaction\.update\((.*?)\);", verifier) ==
            [r'b"fv-zdr/recipient-slots/public-fixture/v1\0"', "[selector]"], "verifier fixture input")
    require(re.findall(r"completion\.update\((.*?)\);", verifier) ==
            [r'b"fv-zdr/recipient-slots/accepted/v2\0"', r'b"fv-zdr/recipient-slots/accepted/v1\0"',
             "challenge", "transaction.finalize()", "digest"], "verifier outer input")
    for snippet in ("ifargs.len()==8{letservice_challenge=config::hex::<32>(&args[6])?",
                    "constMAX_OFFER:usize=12_438;", "if!(177..=MAX_OFFER).contains(&offer.len())",
                    "service_digest=Some(digest.finalize());",
                    "ifletSome(digest)=service_digest{completion.update(digest);}",
                    'include_bytes!("../aws-root.der"),&quote,now)',
                    "parsed.pcrs!=pcrs||parsed.report_data!=binding||accepted.evidence().binding!=&binding"):
        require(snippet in compact, "completion verifier " + snippet)


def service_origin(origin, pipeline, relay):
    def ordered(text, snippets):
        position = 0
        compact = "".join(text.split())
        for snippet in snippets:
            pos = compact.find(snippet, position)
            require(pos >= 0, "connected service relay " + snippet)
            position = pos + len(snippet)

    ordered(relay, ["client.read_exact(&mutlength)?;", "ifu32::from_be_bytes(length)!=32",
                    "client.read_exact(&mutchallenge)?;", "service.write_all(&challenge)?;",
                    "service.read_exact(&mutlength)?;", "letsize=u32::from_be_bytes(length)asusize;",
                    "if!confined_nitro::recipient::SERVICE_OFFER_SIZES.contains(&size)",
                    "service.read_exact(&mutoffer)?;",
                    "letdigest=confined_nitro::recipient::service_offer_binding(&challenge,&offer)?;",
                    "client.write_all(&offer)?;", "client.flush()?;", "Ok(digest)",
                    "letdigest=exchange_offer(&mutclient,&mutparent)?;", "result.map(|_|digest)"])
    ordered(pipeline, ["Ok((slots,relay.finish()?))"])
    ordered(origin, ["let(slots,service)=super::pipeline::acquire(selector)?;",
                     "recipient::send_guest(&mutprivate,&sink,&origin.deployment,&epoch,&slots)?;",
                     "recipient_child.finish()?;",
                     "recipient::completion_guest(challenge,&transaction(selector),&service)"])


def check():
    source = (ROOT / "tee/nitro/src/recipient.rs").read_text()
    native(source)
    origin = (ROOT / "tee/nitro/src/bin/recipient_origin.rs").read_text()
    tx = re.search(r"fn transaction\(selector: u8\).*?^    }", origin, re.M | re.S)
    require(tx and re.findall(r"digest\.update\((.*?)\);", tx[0]) ==
            [r'b"fv-zdr/recipient-slots/public-fixture/v1\0"', "[selector]"], "fixture digest fields")
    verifier = (ROOT / "tee/nitro/examples/verify-recipient-completion.rs").read_text()
    verifier_layout(verifier)
    pipeline = (ROOT / "tee/nitro/src/bin/recipient_origin/pipeline.rs").read_text()
    relay = (ROOT / "tee/nitro/src/bin/recipient_origin/relay.rs").read_text()
    service_origin(origin, pipeline, relay)
    try:
        service_origin(origin, pipeline, relay.replace("client.write_all(&offer)?;", "client.write_all(&length)?;"))
    except ValueError:
        pass
    else:
        raise ValueError("unchecked service offer accepted in relay")
    try:
        verifier_layout(verifier.replace("completion.update(digest)", "completion.update(challenge)"))
    except ValueError:
        pass
    else:
        raise ValueError("missing service digest accepted in verifier")
    for before, after in [("hash.update(epoch)", "hash.update(challenge)"),
                          ("hash.update(transaction)", "hash.update(challenge)"),
                          ("hash.update(service)", "hash.update(challenge)"),
                          ("hash.update(offer);", "hash.update(challenge);"),
                          ("completion_binding_v2(challenge, transaction, service))",
                           "completion_binding_v2(challenge, transaction, challenge))"),
                          ("to_be_bytes()", "to_le_bytes()"),
                          ("&sender_policy.deployment, &binding", "&sender_policy.deployment, epoch"),
                          ("accept_slots(slots)", "accept_slots(request)")]:
        require(before in source, "stale negative control")
        try:
            native(source.replace(before, after))
        except ValueError:
            continue
        raise ValueError(f"undetected source mutation {before}")
    fields = [bytes([i]) * n for i, n in [(1, 32), (2, 32), (3, 32), (7, 5),
                                          (4, 48), (5, 48), (6, 4505)]]
    fields[3] = b"offer"
    data = encode(*fields)
    require(len(data) == 4739 and hashlib.sha256(data).hexdigest() == VECTOR, "fixed vector")
    for i, field in enumerate(fields):
        changed = fields.copy()
        changed[i] = bytes([field[0] ^ 1]) + field[1:]
        require(encode(*changed) != data, f"field {i} omitted")
    for n in (1, 16560):
        fields[3] = bytes(n)
        require(len(encode(*fields)) == n + 4734, "offer boundary")


def verify(verus, exports):
    with tempfile.TemporaryDirectory() as tmp:
        entry = Path(tmp) / "lib.rs"
        entry.write_text("mod recipient_endpoint_binding;\n")
        module = entry.with_name("recipient_endpoint_binding.rs")
        original = (HERE / module.name).read_text()
        module.write_text(original)
        cmd = [str(verus), "--edition=2021", "--crate-type", "lib", "--no-cheating",
               "--triggers-mode", "silent", "--rlimit", "30", "--import",
               f"confined_boundary={exports}/boundary.vir", "--extern",
               f"confined_boundary={exports}/libconfined_boundary.rlib", str(entry)]
        subprocess.run(cmd, cwd=tmp, check=True)
        for before, after in [("let id=[0u8;8]", "let id=[1u8;8]"),
                              ("+t.second@+t.cipher", "+t.second@"),
                              (" + seq![q.selector]", " + seq![0u8]"),
                              (" + q.service_challenge@", " + q.fixture.challenge@"),
                              ("+ A::sha256(service_input(q))@", "+ A::sha256(fixture_input(q.fixture))@"),
                              ("claim.binding,&a.hash256(encoded)", "claim.binding,pin")]:
            require(original.count(before) == 1, "stale Verus control")
            module.write_text(original.replace(before, after))
            result = subprocess.run(cmd, cwd=tmp, capture_output=True, text=True)
            require(result.returncode != 0 and "verification results::" in result.stdout
                    and "0 errors" not in result.stdout, "expected failed Verus obligation")



if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exports", type=Path, help="directory containing pinned confined_boundary exports")
    parser.add_argument("--verus", type=Path, default=Path("verus"))
    args = parser.parse_args()
    check()
    if args.exports:
        verify(args.verus, args.exports.resolve())
    print("Verified recipient transcript vector, field layout and native authorization gates.")
