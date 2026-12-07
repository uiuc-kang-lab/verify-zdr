"""Stage the private ingress candidate into a disposable copy of the Nitro workspace."""
import argparse
from pathlib import Path

HERE = Path(__file__).resolve().parent


def replace(data, old, new):
    if data.count(old) != 1:
        raise ValueError(f"unexpected origin source at {old[:64]!r}")
    return data.replace(old, new)


def install(root):
    nitro = root / "tee/nitro"
    origin = nitro / "src/bin/recipient_origin.rs"
    pipeline = nitro / "src/bin/recipient_origin/pipeline.rs"
    body = origin.read_text()
    stages = pipeline.read_text()
    body = replace(body, "//! Common measured origin and addressed recipient for the two public hardware\n//! qualification cases. Only a challenge-bound NSM completion document leaves.",
                   "//! Private ingress candidate. The external caller authenticates the origin before submission.")
    stages = replace(stages, "pub fn acquire(case_id: u8)", "pub fn acquire(input: &[u8; 65])")
    stages = replace(stages, "    let input = record(case_id)?;\n", "")
    stages = replace(stages, "writer.write_all(&input)?", "writer.write_all(input)?")
    stages = replace(stages, " || bit != 1 - case_id", "")
    start = stages.index("fn record(")
    stop = stages.index("pub(super) fn now()", start)
    stages = stages[:start] + "#[cfg(test)]\n" + stages[start:]
    body = replace(body, "mod pipeline;", 'mod pipeline;\n#[path="recipient_origin/private_ingress.rs"] mod private_ingress;')
    body = replace(body, "    use sha2::{Digest, Sha256};", "    use super::private_ingress;")
    start = body.index("    fn transaction(")
    stop = body.index("    fn deadline(", start)
    body = body[:start] + body[stop:]
    body = replace(body, "        let mut selector = [0u8; 1];\n        channel.read_exact", "        channel.read_exact")
    body = replace(body, "        channel.read_exact(&mut selector)?;\n", "")
    body = replace(body, "|slots| fixture_matches(selector[0], slots)", "|_| Ok(())")
    start = body.index("    fn qualify(")
    stop = body.index("        let (origin, sink)", start)
    body = body[:start] + "    fn deliver(input: &[u8; 65]) -> io::Result<()> {\n" + body[stop:]
    body = replace(body, "        private.write_all(&[selector])?;\n", "")
    body = replace(body, "let (slots, service) = super::pipeline::acquire(selector)?;",
                   "let (slots, _service) = super::pipeline::acquire(input)?;")
    body = replace(body, "recipient_child.finish()?;\n        recipient::completion_guest(challenge, &transaction(selector), &service)",
                   "recipient_child.finish()")
    body = replace(body, "libc::VMADDR_CID_ANY, 5120", "libc::VMADDR_CID_ANY, private_ingress::PORT")
    start = body.index("        let mut challenge = [0u8; 32];")
    stop = body.index("\n}\n\nfn main()", start)
    body = body[:start] + """        let (origin, _) = recipient::self_guest_policies()?;
        let mut nsm = confined_nitro::nsm::Nsm::open().map_err(|_| invalid())?;
        private_ingress::serve(&mut host, origin.deployment.executable, &mut nsm,
            Box::new(confined_nitro::nsm::NsmResolver), deliver)
    }""" + body[stop:]
    # Keep the client template and its shared module below a subdirectory so Cargo
    # does not auto-discover the module itself as an independent example target.
    client = nitro / "examples/private-ingress-client"
    client.mkdir()
    verifier = nitro / "examples/verify-private-ingress"
    verifier.mkdir()
    for target, source in [
        (client / "main.rs", "private_ingress_client.rs"),
        (verifier / "main.rs", "verify_private_ingress.rs"),
        (client / "private_ingress.rs", "private_ingress.rs"),
        (pipeline.with_name("private_ingress.rs"), "private_ingress.rs"),
        (nitro / "tests/private_ingress.rs", "test_private_ingress.rs"),
    ]:
        with target.open("xb") as out:
            out.write((HERE / source).read_bytes())
    pipeline.write_text(stages)
    origin.write_text(body)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source", type=Path)
    args = cli.parse_args()
    if args.source.resolve() == HERE.parents[1]:
        cli.error("pass a disposable source copy")
    install(args.source)
