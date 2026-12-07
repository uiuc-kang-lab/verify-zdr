"""Offline preflight for the opt-in x86 prepared client, with no launch or enrollment.

Pass the inspected service.eif with --image, or select --owner-only to check
the client assets without image evidence. An optional independently built
preparation probe exercises the real prepare_cover function after its caller's
handshake boundary. Generate its source with check_canonical_batch_native.
write_preparation_probe(STAGE/'tee') and build --bin audit-preparation in the
candidate workspace with the same target. Its digest is a separate test pin.
"""
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
import argparse
import json
import os
from pathlib import Path
import shlex
import socket
import subprocess
import tempfile
import threading
import time

from addressed_reference import digest
from check_canonical_client_roles import CLIENT
from development_profiles import SEPARATE_DEADLINES_POLICY
from mailbox_shadow import public_hello_request
from replay_session import read_frames
from replay_shared_writer_launch import measured_image
from session import checkpoint_profile
from trusted_mailbox_epoch import SHARED_ENCODERS, ReceiptSlot, collect

ENCODER = 'c7b0da8cfe2275be826b8cc901c97a5737ac172ef5561d036d011a969039fb75'
HERE = Path(__file__).resolve().parent


def archived_offer_control(command, policy, role):
    frames = read_frames((HERE/'dispatcher-cover-absolute-wait-fixture/public-frames.bin').read_bytes())
    offer = frames['offer']
    owner, endpoint = socket.socketpair()
    with owner, endpoint, socket.socket() as listener:
        listener.bind(('127.0.0.1',0))
        listener.listen()
        listener.settimeout(30)
        addr = f'127.0.0.1:{listener.getsockname()[1]}'
        with subprocess.Popen([*command,policy,addr,'2'],stdin=endpoint,stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE,env=dict(os.environ,V3_TRUSTED_CLIENT_ROLE=role)) as child:
            endpoint.close()
            try:
                with listener.accept()[0] as peer:
                    peer.settimeout(30)
                    peer.sendall(len(offer).to_bytes(4,'big') + offer)
                    peer.shutdown(socket.SHUT_WR)
                    with peer.makefile('rb') as stream:
                        wire = stream.read(37)
                stdout, stderr = child.communicate(timeout=30)
                owner.settimeout(5)
                if (len(wire)!=36 or wire[:4]!=bytes.fromhex('00000020') or wire[4:]==frames['challenge']
                        or child.returncode!=1 or stdout or b'request failed' not in stderr or owner.recv(1)):
                    raise ValueError('unexpected candidate transcript for the archived offer')
            finally:
                if child.poll() is None:
                    child.kill()


def probe_owner(work, encoder, probe, runner, prompt, expected):
    # The existing collector starts its encoder by pathname. Keep its real
    # event loop and waitpid/pidfd path when using a userspace emulator.
    wrapper = work/'encode-under-runner'
    if runner and not wrapper.exists():
        wrapper.write_text('#!/bin/sh\nexec '+shlex.join([str(p) for p in [*runner,encoder]])+' "$@"\n')
        wrapper.chmod(0o700)
    owner, endpoint = socket.socketpair()
    mailbox, worker = socket.socketpair(socket.AF_UNIX,socket.SOCK_DGRAM)
    with owner, endpoint, mailbox, worker, tempfile.TemporaryFile() as source:
        source.write(prompt)
        source.seek(0)
        with subprocess.Popen([*runner,probe,'cover'],stdin=endpoint,stdout=subprocess.PIPE) as child:
            endpoint.close()
            timer = threading.Timer(90,child.kill)
            timer.start()
            try:
                events = {}
                slot = ReceiptSlot(time.monotonic_ns()+90_000_000_000)
                status = collect(child,owner,mailbox,wrapper if runner else encoder,source,None,
                                 slot,events,prepared_mailbox=True)
                output = child.stdout.read()
            finally:
                timer.cancel()
                timer.join()
                if child.poll() is None:
                    child.kill()
        if (events.get('prompt_accepted') is not expected
                or not 0 < events['prompt_query_ns'] <= events['prompt_decision_ns']
                or (status,output) != ((0,public_hello_request()) if expected else (2,b''))
                or 'cutoff_query_ns' in events or slot.bit is not None):
            raise ValueError('different preparation reply, public candidate request, or unexpected cutoff')


def probe_handoff(work, encoder, probe, runner, mode, model=None):
    from candidate_owner_handoff import CandidateOwnerReference
    from notification_receiver import receive_packet
    # The host pidfd identifies the emulator process in a cross-architecture
    # control. Keep its socket identity separate from target enrollment.
    expected = int(mode == "completed")
    with ExitStack() as stack:
        if model is None:
            ref = CandidateOwnerReference(work/"notify", 60, None, direct_joined_handoff=True,
                                         encoder=encoder, private_prompt=b"hello")
        else:
            from candidate_model_control import ComputedOwnerControl, PROMPT
            pool = stack.enter_context(ThreadPoolExecutor(max_workers=1))
            ref = ComputedOwnerControl(work/"notify", 210, None, direct_joined_handoff=True,
                                       encoder=encoder, private_prompt=PROMPT, pool=pool, execute=model)
        for sock in (ref.socket, ref.port, ref.client_end):
            stack.enter_context(sock)
        stack.callback(ref.path.unlink, missing_ok=True)
        child = stack.enter_context(subprocess.Popen([*runner,probe,mode], stdin=ref.client_end,
                                                     env=ref.env, stdout=subprocess.DEVNULL))
        stack.callback(child.kill)
        pidfd = stack.enter_context(os.fdopen(os.pidfd_open(child.pid), "rb", buffering=0))
        ref.client_pid, ref.enrolled_inode = child.pid, os.fstat(pidfd.fileno()).st_ino
        ref._qualify_ticket_endpoint(child.pid, ref.enrolled_inode)
        # Start with a private ready slot to exercise the existing *ticket*
        # authorization independently of model execution and request transport.
        if model is None:
            ref.record = b"V3A1"+bytes(12)
            ref.mark_prepared(ref.start_ns)
        thread = ref.supply(child,work,watch_pending=False)
        def finish_worker():
            with ref.lock:
                ref.closing = True
            child.kill()
            ref.port.shutdown(socket.SHUT_RD)
            thread.join()
        stack.callback(finish_worker)
        ref.socket.settimeout((ref.deadline-ref.start_ns)/1e9+10)
        try:
            data, stamp, pid, inode = receive_packet(ref.socket)
        except TimeoutError as error:
            raise ValueError(f"missing {mode} notification (status {child.poll()}, owner phase {ref.owner_phase})") from error
        if model is not None:
            fixture = json.loads((HERE/"dispatcher-cover-absolute-wait-fixture/addressed-reference.json").read_bytes())
            expected = ref.check_computation(fixture)
        if (data,pid,inode) != (bytes([expected]),child.pid,ref.enrolled_inode):
            raise ValueError("different qualified handoff notification")
        if child.wait(timeout=8) != 1-expected:
            raise ValueError("unexpected candidate checkpoint exit")
        thread.join(timeout=2)
        if thread.is_alive() or ref.authorized != expected:
            raise ValueError("missing qualified cutoff exchange")
        if ref.owner_phase != ("ticket" if mode == "completed" else "zero-before-admission"):
            raise ValueError("different candidate admission order")
        ref.check_ticket_eof()
        ticket = json.loads((work/"local-ticket.json").read_bytes())
        if not (ref.ticket_receipt["bit"] == ticket["local_receipt"] == int(mode == "completed")
                and ticket["bit"] == expected
                and ref.deadline <= ref.ticket_receipt["observed_ns"] <= ticket["sampled_ns"]
                <= ticket["supplied_ns"] <= stamp and ref.deadline + ref.release_delay_ns <= stamp):
            raise ValueError("different receipt or cutoff/publication clock order")
        return expected


def check(client, policy, image, runner, probe, probe_pin, handoff=None, handoff_pin=None, model_reference=None, weights=None):
    encoder = client.with_name('mailbox-encode')
    if (digest(client),digest(encoder),digest(policy)) != (CLIENT,ENCODER,SEPARATE_DEADLINES_POLICY):
        raise ValueError('different candidate client, sibling mailbox encoder, or policy')
    result = dict(client_sha256=CLIENT,encoder_sha256=ENCODER,policy_sha256=SEPARATE_DEADLINES_POLICY,
                  supplied_eif_sha256=measured_image(image)['image_sha256'] if image else None,
                  historical_owner_mapping=SHARED_ENCODERS.get(CLIENT)==ENCODER)
    try:
        checkpoint_profile(None,210,None,CLIENT)
        result['strict_cutoff_profile_accepted'] = True
    except ValueError as error:
        result['strict_cutoff_profile_accepted'] = False
        result['strict_cutoff_profile_reason'] = str(error)
    if (probe is None) != (probe_pin is None) or (probe and digest(probe)!=probe_pin):
        raise ValueError('separate preparation probe and matching independent pin required')
    for role in ('genuine','cover'):
        archived_offer_control([*runner,client],policy,role)
    result['archived_offer_rejected_before_role_io'] = True
    if probe:
        with tempfile.TemporaryDirectory() as tmp:
            for prompt, expected in [('Привет!'.encode(),True),(b'\xff',False)]:
                probe_owner(Path(tmp),encoder,probe,runner,prompt,expected)
        result['separate_preparation_probe'] = dict(sha256=probe_pin, owner_admission=[1,0])
    if (handoff is None) != (handoff_pin is None) or (handoff and digest(handoff)!=handoff_pin):
        raise ValueError("separate owner handoff probe and matching independent pin required")
    if (model_reference is None) != (weights is None) or (model_reference and not handoff):
        raise ValueError("computed control requires a handoff probe, reference and checkpoint")
    if handoff:
        with tempfile.TemporaryDirectory() as tmp:
            work=Path(tmp)
            command=encoder
            if runner:
                command=work/"encode-under-runner"
                command.write_text('#!/bin/sh\nexec '+shlex.join([str(p) for p in [*runner,encoder]])+' "$@"\n')
                command.chmod(0o700)
            with ExitStack() as controls:
                if model_reference:
                    from candidate_model_control import WEIGHTS, model_executor
                    pin, execute = controls.enter_context(model_executor(model_reference, weights, runner))
                pool = controls.enter_context(ThreadPoolExecutor(max_workers=4))
                if model_reference:
                    (work/"computed").mkdir()
                    computed = pool.submit(probe_handoff,work/"computed",command,handoff,runner,"completed",execute)
                trials = []
                for mode in ("completed","late","failed"):
                    (work/mode).mkdir()
                    trials.append(pool.submit(probe_handoff,work/mode,command,handoff,runner,mode))
                for trial in trials:
                    trial.result()
                if model_reference:
                    result["computed_owner_handoff"] = dict(reference_sha256=pin,
                        checkpoint_sha256=WEIGHTS, local_receipt=1, qualified_bit=computed.result())
        result["separate_owner_handoff_probe"] = dict(sha256=handoff_pin, qualified_bits=[1,0,0])
    return result


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('client',type=Path)
    parser.add_argument('policy',type=Path)
    mode=parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--image',type=Path)
    mode.add_argument('--owner-only',action='store_true')
    parser.add_argument('--qemu',type=Path)
    parser.add_argument('--preparation-probe',type=Path)
    parser.add_argument('--probe-sha256')
    parser.add_argument('--handoff-probe',type=Path,help='separate audit-handoff from candidate_owner_handoff.write_handoff_probe')
    parser.add_argument('--handoff-sha256')
    parser.add_argument('--model-reference',type=Path,help='pinned static x86 helper or native ARM64 control')
    parser.add_argument('--weights',type=Path,help='pinned Qwen checkpoint for the computed handoff')
    args=parser.parse_args()
    print(json.dumps(check(args.client.resolve(),args.policy.resolve(),args.image,
                           [args.qemu.resolve()] if args.qemu else [],
                           args.preparation_probe,args.probe_sha256,args.handoff_probe,args.handoff_sha256,
                           args.model_reference,args.weights),indent=2))
