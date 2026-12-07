"""Run socket regressions against the independent service in a staged TEE workspace.

Usage: python3 check_service_supervisor_runtime.py STAGE/tee
The temporary test crate shortens the poll offset from 180 seconds to one.
The extra response second, socket operations, slot and shutdown remain the
staged implementations. Cargo uses only the local offline dependencies.
"""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def run(tee, specialized=False, joined=False):
    source = tee/"nitro/src/protocol"
    gate = (source/"response_release.rs").read_text()
    clock = (HERE/"independent_service_poll.rs").read_text()
    expected_worker = (HERE/"supervised_model.rs").read_text()
    if specialized:
        from stage_supervised_model import specialized_worker_source
        expected_worker = specialized_worker_source(expected_worker)
    if (gate.count(clock) != 1 or gate.count("const DELAY_SECONDS: i64 = 180;") != 1
            or (source/"supervised_model.rs").read_text() != expected_worker):
        raise ValueError("expected the current independently timed service stage")
    with tempfile.TemporaryDirectory() as scratch:
        work = Path(scratch)
        src = work/"src"
        src.mkdir()
        # Observe completion without joining or reading a timer result. This
        # lets the peer change socket state strictly after the real poll,
        # even if the test starts under heavy scheduling contention.
        observe_waiters = """
#[cfg(test)]
pub(super) fn completed_before_consumption(clock: &PollDeadline) -> bool {
    fn completed<T>(wait: &Waiter<T>) -> bool {
        wait.result.get().is_none()
            && wait.thread.lock().unwrap().as_ref().is_some_and(|worker| worker.is_finished())
    }
    clock.armed.get().is_some_and(|armed| completed(&armed.cancellation) && completed(&armed.publication))
}
"""
        (src/"response_release.rs").write_text(gate.replace("const DELAY_SECONDS: i64 = 180;",
                                                            "const DELAY_SECONDS: i64 = 1;") + observe_waiters)
        if joined:
            from stage_joined_service import joined as join_before_response
            worker = join_before_response(expected_worker)
            hook = "let sampled = inner.invoke(request, output);"
            if worker.count(hook) != 1:
                raise ValueError("missing test observation point")
            (src/"supervised_model.rs").write_text(worker.replace(hook, hook + " crate::after_sample();"))
            shutil.copyfile(HERE/"test_joined_service.rs", src/"lib.rs")
        else:
            shutil.copyfile(source/"supervised_model.rs",src/"supervised_model.rs")
            shutil.copyfile(HERE/"test_service_supervisor.rs",src/"lib.rs")
        manifest = f'''[package]
name = "v3-service-supervisor-control"
version = "0.0.0"
edition = "2021"

[dependencies]
confined-boundary = {{ path = {json.dumps(str(tee/"boundary"))} }}
confined-inference = {{ path = {json.dumps(str(tee.parent))}, features = ["v3-oblivious"] }}
zeroize = {{ version = "=1.8.2", features = ["alloc"] }}
nix = {{ version = "=0.31.4", default-features = false, features = ["time", "poll", "socket"] }}
libc = "0.2"
'''
        (work/"Cargo.toml").write_text(manifest)
        subprocess.run(["cargo","test","--offline","--lib"],cwd=work,check=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("tee",type=Path)
    cli.add_argument("--specialize-worker-initializer", action="store_true")
    cli.add_argument("--joined-response", action="store_true")
    args = cli.parse_args()
    run(args.tee.resolve(strict=True), args.specialize_worker_initializer, args.joined_response)
