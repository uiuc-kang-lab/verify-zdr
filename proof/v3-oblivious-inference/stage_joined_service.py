"""Install the opt-in join-before-authenticated-response service in a fresh stage."""
import argparse
from pathlib import Path

from stage_supervised_model import specialized_worker_source

HERE = Path(__file__).resolve().parent


def joined(source):
    original = (HERE / "supervised_model.rs").read_text()
    if source not in (original, specialized_worker_source(original)):
        raise ValueError("expected the historical supervised evaluator in a fresh stage")
    anchor = "pub(super) fn exchange("
    source = source.replace(anchor, (HERE / "joined_service_handler.rs").read_text() + "\n" + anchor)
    source = source.replace("serve: impl FnOnce(&mut AtCutoff<'_>)", "serve: impl FnOnce(&mut Joined<'_, '_>)")
    before, tail = source.split("        let mut handler = AtCutoff")
    _, after = tail.split("        result.and(closed)")
    return before + """        let mut handler = Joined {
            inner: Some(AtCutoff { job, deadline, slot: &slot }),
            worker: Some(worker),
            failed: false,
        };
        let result = serve(&mut handler);
        // Authentication may have rejected the frame before invoking the handler.
        drop(handler.inner.take());
        let closed = deadline.finish_transport();
        handler.finish()?;
        result.and(closed)""" + after


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("tee", type=Path)
    worker = cli.parse_args().tee / "nitro/src/protocol/supervised_model.rs"
    worker.write_text(joined(worker.read_text()))
