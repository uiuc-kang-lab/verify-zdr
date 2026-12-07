"""Use the verified fixed-record encoder for local client and mailbox preparation."""
from pathlib import Path


def install(dest, replace):
    src = dest / "src"
    driver = Path(__file__).resolve().parent
    module = src / "canonical_record.rs"
    module.write_text((driver / "preloaded_request_proof.rs").read_text())
    replace(module, "use confined_inference::{", "use crate::{")
    replace(module, "use confined_inference::tokenizer::", "use crate::tokenizer::")
    replace(module, 'use confined_inference::tokenizer;\n#[path="fixed_utf8.rs"] mod fixed_utf8;\n'
            '#[path="rejection_padding.rs"] mod rejection_padding;\n#[path="canonical_input.rs"] mod canonical_input;',
            'use crate::tokenizer;\nuse crate::tokenizer::verified_encode::formatted_template::in_place_format::canonical_input;')
    replace(module, "tokenized==v3_prompt::prepared_model(canonical_user(record@)).is_ok()",
            "tokenized==input_model(record@).is_ok()")
    replace(module, "    result.is_ok()\n", "    accepted\n")
    replace(src / "lib.rs", "pub mod v3_prompt;", 'pub mod v3_prompt;\n#[cfg(feature = "v3-oblivious")]\npub mod canonical_record;')
    client = dest / "tee/nitro/src/bin/client.rs"
    install_checkpoint_publication(client, replace)
    text = client.read_text()
    start = text.index("fn read_preloaded(")
    end = text.index("\n}", start)
    replace(client, text[start:end], '''fn read_preloaded(input: &mut impl Read) -> std::io::Result<Zeroizing<[u8; 65]>> {
    let mut record = Zeroizing::new([0u8; 65]);
    input.read_exact(record.as_mut_slice())?;
    Ok(record)''')
    helper = '''#[derive(Debug)]
struct RejectedInput;

impl std::fmt::Display for RejectedInput {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("V3 input rejected")
    }
}

impl std::error::Error for RejectedInput {}

fn encode_preloaded(record: &[u8;65], body: &mut [u8; confined_inference::v3_wire::REQUEST_BYTES]) -> bool {
    let mut template = Zeroizing::new([0u8; 136]);
    let mut ids = Zeroizing::new([0u32; confined_inference::v3_prompt::PREFILL_SLOTS]);
    confined_inference::canonical_record::prepare(record, body, &mut template, &mut ids)
}

'''
    text = client.read_text()
    for role in ("genuine", "cover"):
        start = text.index(f"fn prepare_{role}(")
        end = text.index("\n}", start)
        head = text[start:text.index(" -> ",start)] + " -> std::io::Result<bool> {"
        body = '''
    let record = read_preloaded(&mut unbuffered(&std::io::stdin())?)?;
    let accepted = encode_preloaded(&record, body);''' if role == "genuine" else '''
    let mut owner = unbuffered(&std::io::stdin())?;
    let record = read_preloaded(&mut owner)?;
    owner.write_all(b"P")?;
    let encoded = encode_preloaded(&record, body);
    let mut decision = [0u8; 1];
    owner.read_exact(&mut decision)?;
    let accepted = encoded & (decision == [1]);'''
        replace(client, text[start:end], (helper if role=="genuine" else "") + head + body + '''
    Ok(accepted)''')
        release = f"let prepared = prepare_{role}(&mut body);\n    release.wait()?;\n    prepared?;"
        replace(client, release, release.replace("    prepared?;", "    if !prepared? { return Err(Box::new(RejectedInput)); }"))
    mailbox = dest / "tee/nitro/src/bin/mailbox-encode.rs"
    text = mailbox.read_text()
    start = text.index("#[cfg_attr(test,derive(Debug))]")
    end = text.index("fn main()", start)
    replace(mailbox, text[start:end], '''fn prepare_request(body: &mut [u8; confined_inference::v3_wire::REQUEST_BYTES]) -> std::io::Result<()> {
    let mut template = Zeroizing::new([0u8; 136]);
    let mut source = PromptSource(unbuffered(&std::io::stdin())?);
    let len = confined_boundary::prompt::template_reader::read_into(&mut source, &mut template)?;
    let mut record = Zeroizing::new([0u8; 65]);
    record[0] = len.unwrap_or(65) as u8;
    record[1..].copy_from_slice(&template[17..81]);
    let mut ids = Zeroizing::new([0u32; confined_inference::v3_prompt::PREFILL_SLOTS]);
    confined_inference::canonical_record::prepare(&record, body, &mut template, &mut ids);
    Ok(())
}

''')


def install_checkpoint_publication(client, replace):
    driver = Path(__file__).resolve().parent
    # Cargo auto-discovers top-level src/bin/*.rs as binaries.
    publication = client.parent / "public_notification/checkpoint_publication.rs"
    publication.write_text((driver / publication.name).read_text())
    replace(client, "mod public_notification;",
            '#[path="public_notification/checkpoint_publication.rs"] mod checkpoint_publication;\nmod public_notification;')
    for role in ("genuine_checkpoint", "client_checkpoint"):
        module = client.parent / role / "mod.rs"
        replace(module, """            if qualifying(&response) {
                let mut slot = publish.lock().map_err(|_| io::Error::other("checkpoint poisoned"))?;
                // The clock read inside the lock linearizes this protected commit.
                if monotonic_ns()? < deadline { *slot = Some(response); }
            }
            Ok(())""", """            let eligible = qualifying(&response);
            crate::checkpoint_publication::publish(publish,response,eligible,deadline)""")
        replace(module, "u8::from(record.is_some())",
                "u8::from(record.as_ref().is_some_and(|(_,eligible)| *eligible))")
        if role == "genuine_checkpoint":
            replace(module, 'record.ok_or_else(|| io::Error::other("no addressed record at checkpoint"))',
                    'record.filter(|(_,eligible)| *eligible).map(|(response,_)| response)\n'
                    '            .ok_or_else(|| io::Error::other("no addressed record at checkpoint"))')


def install_uniform_qualification(dest, replace):
    """Stage the opt-in client's public-capacity response workspace after both worker roles are installed."""
    from stage_uniform_header import install as install_header
    install_header(dest, replace)
    driver = Path(__file__).resolve().parent
    channel = dest / "tee/src/channel.rs"
    replace(channel, "pub struct Response {\n    storage: SecretBuffer,",
            "pub struct Response {\n    used: usize,\n    storage: SecretBuffer,")
    original = channel.read_text()
    start = original.index("        let status=match code {", original.index("pub fn from_adapter_parts("))
    end = original.index("\n    }", start)
    replace(channel, original[start:end], """        let used = storage.len();
        Self::from_padded_adapter_parts(storage, code, used)""")
    replace(channel, "&self.storage.as_slice()[RESPONSE_HEADER..]",
            "&self.storage.as_slice()[RESPONSE_HEADER..self.used]")
    with channel.open("a") as body:
        body.write("\n" + (driver / "qualification_body.rs").read_text())

    protocol = dest / "tee/nitro/src/protocol.rs"
    replace(protocol, """    let mut exact=SecretBuffer::new(n);
    exact.as_mut_slice().copy_from_slice(&plaintext.as_slice()[..n]);
    Response::from_adapter_parts(exact,code).map_err(failed)""",
            "    Response::from_padded_adapter_parts(plaintext,code,n).map_err(failed)")
    client = dest / "tee/nitro/src/bin/client.rs"
    target = client.parent / "public_notification/response_qualification.rs"
    target.write_text((driver / target.name).read_text())
    replace(client, "mod public_notification;",
            '#[path="public_notification/response_qualification.rs"] mod response_qualification;\nmod public_notification;')
    old = """|response| {
        if response.status() != ResponseStatus::Complete { return false; }
        let Ok(record) = <&[u8; v3_wire::RESPONSE_BYTES]>::try_from(response.body()) else { return false; };
        genuine_checkpoint::record::qualifies(record)
    }"""
    text = client.read_text()
    if text.count(old) != 2:
        raise ValueError("expected both checkpoint qualification closures")
    client.write_text(text.replace(old, "response_qualification::qualifies"))


if __name__ == "__main__":
    import argparse
    from stage import replace

    cli = argparse.ArgumentParser(description="Install uniform qualification in a staged admitted-ordering client")
    cli.add_argument("source",type=Path)
    install_uniform_qualification(cli.parse_args().source,replace)
