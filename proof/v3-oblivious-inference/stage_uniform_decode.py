"""Stage the opt-in authenticated genuine post-checkpoint decoder."""
import argparse
from pathlib import Path

from stage import replace


def install(source):
    client = source/"tee/nitro/src/bin/client.rs"
    module = client.parent/"public_notification/uniform_decode.rs"
    module.write_text(Path(__file__).with_name(module.name).read_text())
    replace(client,"mod public_notification;",'#[path="public_notification/uniform_decode.rs"] mod uniform_decode;\nmod public_notification;')
    text = client.read_text()
    start = text.index("    let response = response?;")
    end = text.index("\n}",start)
    replace(client,text[start:end],'''    let (response, ready) = response?;
    zeroize::Zeroize::zeroize(body.as_mut_slice());
    uniform_decode::finish(&response, ready, || unbuffered(&std::io::stdout()))''')
    coordinator = client.parent/"genuine_checkpoint/mod.rs"
    text = coordinator.read_text()
    old = "qualifying: impl FnOnce(&T) -> bool + Send) -> io::Result<T>"
    if text.count(old) != 2:
        raise ValueError("expected genuine request and coordinator signatures")
    coordinator.write_text(text.replace(old,old.replace("io::Result<T>","io::Result<(T,bool)>")))
    replace(coordinator,'''        let record = slot.lock().map_err(|_| io::Error::other("checkpoint poisoned"))?.take();
        dispatcher.latch(u8::from(record.as_ref().is_some_and(|(_,eligible)| *eligible)))?;''','''        let ready = cutoff_ready(&slot)?;
        dispatcher.latch(u8::from(ready))?;''')
    replace(coordinator,'''        record.filter(|(_,eligible)| *eligible).map(|(response,_)| response)
            .ok_or_else(|| io::Error::other("no addressed record at checkpoint"))''','''        let response = take_joined(&slot)?;
        Ok((response,ready))''')
    replace(coordinator,"pub mod record;",'''#[inline(never)]
fn cutoff_ready<T>(slot: &Mutex<Option<(T,bool)>>) -> io::Result<bool> {
    let slot = slot.lock().map_err(|_| io::Error::other("checkpoint poisoned"))?;
    Ok(slot.as_ref().is_some_and(|(_,eligible)| *eligible))
}

#[inline(never)]
fn take_joined<T>(slot: &Mutex<Option<(T,bool)>>) -> io::Result<T> {
    slot.lock().map_err(|_| io::Error::other("checkpoint poisoned"))?.take()
        .map(|(response,_)| response)
        .ok_or_else(|| io::Error::other("missing joined checkpoint response"))
}

pub mod record;''')


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source",type=Path)
    install(cli.parse_args().source)
