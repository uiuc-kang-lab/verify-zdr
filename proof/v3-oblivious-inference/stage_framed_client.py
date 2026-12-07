"""Build the genuine fixed-frame producer beside the enrolled common-refusal client."""
import argparse
from pathlib import Path


def install(source, *, joined_sender=False, direct_frame_write=False):
    if direct_frame_write and not joined_sender:
        raise ValueError("direct frame writes require the joined sender")
    bins = source / "tee/nitro/src/bin"
    decoder = bins / "public_notification/uniform_decode.rs"
    body = decoder.read_text()
    if "let release = ready & complete &" not in body:
        raise ValueError("expected the common-refusal decoder")
    framed = decoder.with_name("framed_decode.rs")
    client = (bins / "client.rs").read_text()
    for original, replacement in (
        ('public_notification/uniform_decode.rs', 'public_notification/framed_decode.rs'),
        ('    let prepared = prepare_genuine(&mut body);',
         '    let mut pipe = uniform_decode::frame_pipe()?;\n    let prepared = prepare_genuine(&mut body);'),
        ('uniform_decode::finish(&response, ready, || unbuffered(&std::io::stdout()))',
         'Ok(uniform_decode::write_frame(&response, ready, &mut pipe)?)'),
    ):
        if client.count(original) != 1:
            raise ValueError("unexpected genuine client source")
        client = client.replace(original, replacement)
    if joined_sender:
        checkpoint = bins / "client_checkpoint/mod.rs"
        coordinator = checkpoint.read_text()
        terminal = 'if bit[0] == 1 { Ok(()) } else { Err(io::Error::other("no addressed record at checkpoint")) }'
        if coordinator.count(terminal) != 1 or client.count("mod client_checkpoint;") != 1:
            raise ValueError("unexpected cover checkpoint completion")
        # All validation, publication and join errors still return through ?.
        # The receipt gate has sole responsibility for semantic refusal.
        checkpoint.with_name("joined.rs").write_text(coordinator.replace(terminal, "Ok(())"))
        client = client.replace("mod client_checkpoint;", '#[path="client_checkpoint/joined.rs"] mod client_checkpoint;')
    producer = Path(__file__).with_name("genuine_frame.rs").read_text()
    if direct_frame_write:
        for old, new in (("pipe: &mut impl Write", "pipe: &mut impl FrameSink"),
                         ("pipe.write_all(frame.as_slice())", "pipe.write_fixed(&frame)")):
            if producer.count(old) != 1:
                raise ValueError("unexpected framed producer")
            producer = producer.replace(old, new)
        producer += "\n" + Path(__file__).with_name("direct_frame.rs").read_text()
    framed.write_text(body + "\n" + producer)
    (bins / "nitro-framed-client.rs").write_text(client)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--joined-sender", action="store_true")
    parser.add_argument("--direct-frame-write", action="store_true")
    args = parser.parse_args()
    install(args.source, joined_sender=args.joined_sender, direct_frame_write=args.direct_frame_write)
