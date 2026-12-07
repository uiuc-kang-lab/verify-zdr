"""Install the initialized byte in an independently staged direct-frame cover coordinator."""
import argparse
from pathlib import Path

HERE=Path(__file__).resolve().parent


def install(source):
    bins=source/"tee/nitro/src/bin"
    target=bins/"client_checkpoint/joined.rs"
    if '#[path="client_checkpoint/joined.rs"] mod client_checkpoint;' not in (bins/"nitro-framed-client.rs").read_text():
        raise ValueError("expected the direct framed client")
    data=target.read_text()
    for old,new in (
        ("let slot = Mutex::new(None);","let slot = Mutex::new(cover_readiness_slot::CoverSlot::empty());"),
        ("crate::checkpoint_publication::publish(","cover_readiness_slot::publish("),
        ('let record = slot.lock().map_err(|_| io::Error::other("checkpoint poisoned"))?.take();',
         'let (record, local_receipt) = cover_readiness_slot::freeze(&slot)?;'),
        ("        let local_receipt = u8::from(record.as_ref().is_some_and(|(_,eligible)| *eligible));\n",""),
        ("pub mod record;",'#[path="cover_readiness_slot.rs"] mod cover_readiness_slot;\npub mod record;')):
        if data.count(old)!=1:
            raise ValueError("different staged cover coordinator")
        data=data.replace(old,new)
    slot=target.with_name("cover_readiness_slot.rs")
    with slot.open("xb") as out:
        out.write((HERE/slot.name).read_bytes())
    target.write_text(data)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source",type=Path)
    install(parser.parse_args().source)
