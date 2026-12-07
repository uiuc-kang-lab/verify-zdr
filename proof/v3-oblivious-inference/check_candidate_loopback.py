"""Exercise staged candidate roles over local Noise/TCP with the session test authority.

Use --stage TEE to write the separate audit-loopback target into a staged
canonical workspace. Build it with the client and service features. --probe
runs both roles at 90 and 210 seconds with the original service release gate.
"""
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
import argparse
import json
import os
import platform
from pathlib import Path
import selectors
import shlex
import socket
import subprocess
import tempfile
import time

from addressed_reference import digest
from canonical_candidate_profile import SUPERVISED, candidate
from candidate_model_control import ComputedOwnerControl, PROMPT, WEIGHTS, model_executor
from check_canonical_owner_preflight import ENCODER, HERE
from checkpoint_observer import DISPATCH_DELAY_NS
from notification_receiver import PASS_PIDFD, receive_packet


def stage(tee):
    target = tee / "nitro/src/bin"
    client = (target/"client.rs").read_text()
    tests = (tee/"nitro/tests/session.rs").read_text()
    # Reuse the existing registry fixture and the complete role selection after authentication.
    begin, end = "    let release = request_release::RequestRelease::after_authentication()?;", "\n#[cfg(test)]\nmod tests"
    if client.count("fn main() {") != 1 or client.count(begin) != 1 or client.count(end) != 1:
        raise ValueError("different staged candidate application")
    tail = client.split(begin)[1].split(end)[0]
    registry = tests.split("#[derive(Clone)]\nstruct Authority",1)[1].split("\nfn roundtrip(",1)[0]
    authority = ("mod audit_authority { use confined_tee::{channel::*, policy::*}; use confined_nitro::config::PLATFORM; "
                 "use std::sync::{Arc,Mutex}; #[derive(Clone)] pub(super) struct Authority" +
                 registry.replace("(Arc<Mutex<Option<VerifiedEvidence>>>)", "(pub(super) Arc<Mutex<Option<VerifiedEvidence>>>)") + "\n}")
    # Keep the service's issued-session framing and confirmation. The test
    # prepares model replies before the epoch. Keep the original service clock gate.
    protocol = (tee/"nitro/src/protocol.rs").read_text()
    supervised = (tee/"nitro/src/protocol/supervised_model.rs").is_file()
    peer = ""
    if not supervised:
        adapter, rest = protocol.split("\npub fn serve(",1)
        implementation = "pub fn serve_model" + rest.split("\npub fn serve_model",1)[1].split("\npub fn connect(",1)[0]
        changes = (
            ("pub fn serve_model<F:FnMut()->bool>", "pub fn serve_loopback"),
            ("producer:&mut confined_producer::v3::Producer<'_,F>, deadline:&PollDeadline,",
             "handler: impl FnOnce(&[u8], &mut [u8])->Result<usize,ServiceError>,"),
            ("    let mut gated=response_release::ResponseStream::new(stream,incoming.len(),deadline);",
             "    let producer = &mut Callback(Some(handler));\n"
             "    let deadline = response_release::PollDeadline::default();\n"
             "    let mut gated=response_release::ResponseStream::new(stream,incoming.len(),&deadline);"),
        )
        for old,new in changes:
            if implementation.count(old)!=1:
                raise ValueError("different staged service exchange")
            implementation = implementation.replace(old,new)
        gate = (tee/"nitro/src/protocol/response_release.rs").read_text()
        peer = ("pub use confined_nitro::config;\nmod audit_peer {\n" + adapter +
                "\nmod response_release {\n" + gate + "\n}\n" + implementation + "\n}")
    service = (target/"service.rs").read_text()
    poll = service.split("    let mut workspace=inference::V3Workspace::new()",1)[1].split("    Ok(())",1)[0]
    poll = "    let mut workspace=inference::V3Workspace::new()" + poll
    call = "protocol::serve_model(&mut stream,identity,&mut nsm,Box::new(NsmResolver),"
    if poll.count(call) != 1:
        raise ValueError("different staged service producer or cancellation setup")
    poll = poll.replace(call, "protocol::serve_model(stream,identity,issuer,Box::new(snow::resolvers::DefaultResolver),")
    fd = "let fd=stream.tcp.as_raw_fd();"
    if supervised:
        old = ",fp_environment::establish)?;"
        if poll.count(old) != 1:
            raise ValueError("different independent model worker setup")
        poll = poll.replace(old, ",audit_worker_environment)?;")
        fd = "let fd=std::os::fd::AsFd::as_fd(&stream.tcp).try_clone_to_owned()?;"
    from mailbox_placement import CHECKPOINT_BYTES
    live = ("const MODEL_PIN: [u8;32] = " + str(list(bytes.fromhex(WEIGHTS))) + ";\n"
            "#[path = \"service/fp_environment.rs\"] mod fp_environment;\n"
            "fn audit_live_model(stream:&mut ObservedPeer, identity:confined_tee::policy::DeploymentIdentity, "
            "issuer:&mut audit_authority::Authority, path:&str) -> Result<(),Box<dyn std::error::Error>> {\n"
            "use confined_nitro::inference; use std::os::fd::AsRawFd;\n"
            "assert!(fp_environment::establish()); " + fd + "\n"
            "let model=confined_tee::artifacts::authenticate_private_copy(&mut std::fs::File::open(path)?,"
            + str(CHECKPOINT_BYTES) + "," + str(CHECKPOINT_BYTES) + ",identity.model)?;\n" + poll + "Ok(()) }\n")
    # Observe the authenticated record after the normal protocol returns, even
    # when the client is too late to place it in the checkpoint slot.
    for anchor in ("protocol::request(&mut stream, session, plaintext)",
                   'unbuffered(&std::io::stdin())?.write_all(b"A")\n        })'):
        if client.count(anchor) != 1:
            raise ValueError("different staged role request")
        client = client.replace(anchor, anchor+".map(audit_record)")
    entry = ("fn audit_application(stream: TcpStream, session: confined_tee::channel::ClientSession)"
             " -> Result<(), Box<dyn std::error::Error>> {\n" + begin + tail)
    main = (HERE/"candidate_loopback.rs").read_text()
    if supervised:
        expected = "response.status() == ResponseStatus::Complete && Some(response.body()) == EXPECTED_RECORD.get().map(|r| r.as_slice())"
        if main.count(expected) != 1:
            raise ValueError("different authenticated loopback response check")
        main = main.replace("    if application.is_err()", "    check_held_control();\n    if application.is_err()")
        main = main.replace(expected, "check_supervised(&response)") + (HERE/"supervised_loopback.rs").read_text()
        begin = main.index("        let mut fixture_matched")
        end = main.index('        assert!(fixture_matched, "fixture plaintext mismatch");', begin)
        main = main[:begin] + '        panic!("independent supervisor probe requires live model weights");' + main[main.index("\n",end):]
    (target/"audit-loopback.rs").write_text(client.replace("fn main() {","fn original_main() {") +
        "\n" + authority + "\n" + peer + "\n" + live + "\n" + entry + "\n" + main)


def trial(work, role, mode, probe, runner, encoder, record, execute, fixture, seconds, observe, model=None, hold_result=False, supervised=False):
    work.mkdir()
    cover = role == "cover"
    with ExitStack() as stack:
        if cover:
            pool = stack.enter_context(ThreadPoolExecutor(max_workers=1))
            owner = ComputedOwnerControl(work/"notify", seconds, None, encoder=encoder, private_prompt=PROMPT,
                                         direct_joined_handoff=True, pool=pool, execute=execute)
            for sock in (owner.socket, owner.port, owner.client_end):
                stack.enter_context(sock)
            notify, port, deadline = owner.socket, owner.client_end, owner.deadline
        else:
            notify = stack.enter_context(socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM))
            notify.setsockopt(socket.SOL_SOCKET, socket.SO_PASSCRED, 1)
            notify.setsockopt(socket.SOL_SOCKET, PASS_PIDFD, 1)
            notify.bind(str(work/"notify"))
            port = subprocess.PIPE
            deadline = time.monotonic_ns() + seconds * 10**9
        env = dict(os.environ, V3_CHECKPOINT_SOCKET=str(work/"notify"),
                   V3_CHECKPOINT_MONOTONIC_NS=str(deadline), V3_TRUSTED_CLIENT_ROLE=role)
        if supervised:
            env["V3_AUDIT_SUPERVISED_RESULT"] = "1"
        else:
            env.pop("V3_AUDIT_SUPERVISED_RESULT",None)
        if hold_result:
            env["V3_AUDIT_HOLD_RESULT"] = "1"
        else:
            env.pop("V3_AUDIT_HOLD_RESULT",None)
        command = [*runner,probe,record,record.with_suffix(".request")]
        if model is not None:
            command.append(model)
        child = stack.enter_context(subprocess.Popen(command, env=env, stdin=port, cwd=work,
                                    stdout=subprocess.PIPE, stderr=subprocess.PIPE))
        stack.callback(child.kill)
        pidfd = stack.enter_context(os.fdopen(os.pidfd_open(child.pid), "rb", buffering=0))
        inode = os.fstat(pidfd.fileno()).st_ino
        if cover:
            owner.client_pid, owner.enrolled_inode = child.pid, inode
            owner._qualify_ticket_endpoint(child.pid,inode)
            thread = owner.supply(child,work,watch_pending=False)
            def close_worker():
                with owner.lock:
                    owner.closing = True
                child.kill()
                owner.port.shutdown(socket.SHUT_RD)
                thread.join()
            stack.callback(close_worker)
        else:
            child.stdin.write(PROMPT)
            child.stdin.close()
            child.stdin = None
        with selectors.DefaultSelector() as ready:
            ready.register(notify,selectors.EVENT_READ)
            ready.register(pidfd,selectors.EVENT_READ)
            events = ready.select(max(0, (deadline-time.monotonic_ns())/1e9)+15)
            if not any(key.fileobj is notify for key, _ in events):
                if not events:
                    raise TimeoutError(f"missing {role}/{mode} notification at cutoff")
                _, error = child.communicate(timeout=5)
                raise ValueError(f"{role}/{mode} exited before notification: {error[:1024]!r}")
        data, stamp, pid, sender = receive_packet(notify)
        output, error = child.communicate(timeout=1800 if model is not None else 260)
        on_time = data == b"\1"
        if ((pid,sender) != (child.pid,inode) or stamp < deadline + DISPATCH_DELAY_NS
                or (mode == "short-budget" and on_time)
                or (hold_result and on_time)
                or (mode == "long-budget" and not observe and not hold_result and not on_time)):
            raise ValueError(f"different {role}/{mode} cutoff: bit={data.hex()}, "
                             f"sender_matches={(pid,sender)==(child.pid,inode)}, "
                             f"after_release={stamp >= deadline + DISPATCH_DELAY_NS}, "
                             f"status={child.returncode}, stderr={error[:512]!r}")
        # Exit 1 is reserved for a failed client application after the peer
        # confirmed the digest. Any failed handshake or server assertion aborts.
        expected_stderr = b"held worker observed an authenticated zero-tag response\n" if hold_result else b""
        selection = {}
        if supervised:
            sentinel = hold_result or error == b"authenticated zero-tag miss\n"
            if sentinel and on_time:
                raise ValueError("reserved miss qualified for the recipient")
            if not hold_result:
                expected_stderr = b"authenticated zero-tag miss\n" if sentinel else b"authenticated reference record\n"
            selection["authenticated_record"] = "zero-tag miss" if sentinel else "model reference"
        if child.returncode != int(not on_time) or error != expected_stderr:
            raise ValueError(f"incomplete {role}/{mode} software peer exchange: {error[:512]!r}")
        expected_output = bytes.fromhex(fixture['answer_hex']) if on_time and not cover else b""
        if output != expected_output:
            raise ValueError(f"different {role}/{mode} recipient bytes")
        if cover:
            thread.join(timeout=2)
            if thread.is_alive() or owner.owner_phase not in ("ticket","zero-before-admission"):
                raise ValueError("incomplete credentialed cover exchange")
            owner.check_ticket_eof()
            ticket = owner.ticket_receipt
            if ((mode == "short-budget" and ticket["bit"] != 0) or not deadline <= ticket["observed_ns"] <= stamp
                    or owner.check_computation(fixture,ticket["bit"]) != int(on_time)):
                raise ValueError("different real request receipt or qualified private record")
        return {"role":role, "budget_seconds":seconds, "readiness":data[0],
                "recipient_stdout_bytes":len(output), "service_confirmed":True, **selection}


def check(probe, pin, runner, encoder, reference, weights, observe, live_model=False, budget=None, hold_result=False, supervised=False, serial=False, role_filter=None):
    if budget is not None and (type(budget) is not int or budget not in (90, 210)):
        raise ValueError("expected a 90- or 210-second paired cutoff")
    if hold_result and not supervised:
        raise ValueError("holding the result requires --supervised")
    if supervised and not live_model:
        raise ValueError("the supervised probe requires the live model")
    if role_filter not in (None, "genuine", "cover"):
        raise ValueError("unknown audit role")
    with probe.open("rb") as stream:
        header = stream.read(20)
    if len(header) != 20 or header[:6] != b"\x7fELF\x02\x01":
        raise ValueError("expected a little-endian ELF64 probe")
    machine = int.from_bytes(header[18:20], "little")
    if machine == 62:
        probe_runner = runner
    elif machine == 183 and platform.machine() == "aarch64":
        probe_runner = []
    else:
        raise ValueError("unsupported offline probe architecture")
    encoder_pin = candidate(SUPERVISED).encoder if supervised else ENCODER
    if digest(probe) != pin or digest(encoder) != encoder_pin:
        raise ValueError("different offline probe or encoder")
    fixture = json.loads((HERE/"dispatcher-cover-absolute-wait-fixture/addressed-reference.json").read_bytes())
    with tempfile.TemporaryDirectory() as tmp, model_executor(reference,weights,runner) as (ref_pin,execute):
        work = Path(tmp)
        command = work/"encode"
        command.write_text('#!/bin/sh\nexec '+shlex.join([str(x) for x in [*runner,encoder]])+' "$@"\n')
        command.chmod(0o700)
        with ThreadPoolExecutor(max_workers=1 if serial else 4) as pool:
            records = {role:pool.submit(execute,"prepare",prompt) for role,prompt in
                       (("genuine",PROMPT),("cover",b"hello")) if role_filter is None or role == role_filter}
            for role,future in records.items():
                record = future.result()
                record.check_returncode()
                opened = execute("open",record.stdout)
                opened.check_returncode()
                expected = bytes.fromhex(fixture["answer_hex"]) if role=="genuine" else b"Hello!"
                if len(record.stdout)!=16 or opened.stdout!=expected:
                    raise ValueError("different precomputed service model reply")
                (work/role).write_bytes(record.stdout)
                prompt = PROMPT if role == "genuine" else b"hello"
                request = subprocess.run([*runner,encoder],input=prompt,capture_output=True,timeout=90,check=True).stdout
                if len(request) != 1052 or request[:4] != b"V3Q1":
                    raise ValueError("different candidate model request")
                (work/(role+".request")).write_bytes(request)
            trials = [pool.submit(trial,work/(role+"-"+mode),role,mode,probe,probe_runner,command,work/role,
                                  execute,fixture,seconds,observe,weights.resolve() if live_model else None,hold_result,supervised)
                      for role in records for mode,seconds in (("long-budget",210),("short-budget",90))
                      if budget is None or seconds == budget]
            return dict(authority="session-test-registry",transport="loopback-tcp",
                        probe_sha256=pin, probe_elf_machine=machine, reference_sha256=ref_pin,
                        model_sha256=WEIGHTS, service_model=live_model, **({"supervised_service":True,"encoder_sha256":encoder_pin} if supervised else {}), **({"model_held_through_receipt":True} if hold_result else {}), trials=[f.result() for f in trials])


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--stage",type=Path)
    group.add_argument("--probe",type=Path)
    parser.add_argument("--probe-sha256")
    for name in ("encoder","reference","weights","qemu"):
        parser.add_argument("--"+name,type=Path)
    parser.add_argument("--budget-seconds",type=int,choices=(90,210),help="run only the pair with this common cutoff")
    parser.add_argument("--service-model",action="store_true",help="run the staged service producer on each encrypted request")
    parser.add_argument("--role",choices=("genuine","cover"),help="run a single audit role; the default checks both")
    parser.add_argument("--serial",action="store_true",help="run one local trial at a time")
    parser.add_argument("--supervised",action="store_true",
                        help="use the supervised encoder pin and validate the exact authenticated selection in each trial")
    parser.add_argument("--hold-result-through-receipt",action="store_true",
                        help="supervised model control: hold the private worker until the client receives the authenticated miss")
    parser.add_argument("--observe-cutoff",action="store_true",
                        help="also accept a late long-budget run; check the observed bit, private slot and all frames")
    args=parser.parse_args()
    if args.stage:
        stage(args.stage)
    elif not all((args.probe_sha256,args.encoder,args.reference,args.weights)):
        parser.error("probe mode requires --probe-sha256, --encoder, --reference and --weights")
    else:
        print(json.dumps(check(args.probe.resolve(),args.probe_sha256,[args.qemu.resolve()] if args.qemu else [],
                         args.encoder.resolve(),args.reference,args.weights,args.observe_cutoff,args.service_model,args.budget_seconds,args.hold_result_through_receipt,args.supervised,args.serial,args.role),indent=2))
