"""Stage the fixed-size encrypted dummy exchange on the opt-in uniform-unpack client."""
from pathlib import Path


def install(dest, replace):
    client = dest/"tee/nitro/src/bin/client.rs"
    module = client.parent/"public_notification/uniform_exchange.rs"
    module.write_text(Path(__file__).with_name(module.name).read_text())
    replace(client, "mod public_notification;",
            '#[path="public_notification/uniform_exchange.rs"] mod uniform_exchange;\nmod public_notification;')
    text = client.read_text()
    start = text.index("#[derive(Debug)]\nstruct RejectedInput;")
    end = text.index("fn encode_preloaded(",start)
    replace(client,text[start:end],"")
    for role in ("genuine","cover"):
        replace(client,f"""    let prepared = prepare_{role}(&mut body);
    release.wait()?;
    if !prepared? {{ return Err(Box::new(RejectedInput)); }}""", f"""    let prepared = prepare_{role}(&mut body);
    release.wait()?;
    let admitted = prepared?;
    uniform_exchange::mask_request(&mut body, admitted);""")
    old = "}, response_qualification::qualifies);"
    text = client.read_text()
    if text.count(old) != 2:
        raise ValueError("expected both checkpoint workers to qualify their received response")
    client.write_text(text.replace(old,"}, move |response| uniform_exchange::qualifies(response, admitted));"))

    pub = client.parent/"public_notification/checkpoint_publication.rs"
    text = pub.read_text()
    start = text.index("    let attempt = (|| {")
    end = text.index("    })();",start)
    body = text[start+len("    let attempt = (|| {\n"):end]
    replace(pub,text[start:], "\n".join(line.removeprefix("    ") for line in body.splitlines()) + "\n}\n")


if __name__ == "__main__":
    import argparse
    from stage import replace

    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source", type=Path)
    install(cli.parse_args().source, replace)
