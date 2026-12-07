"""Capture one public V3 fixture using the existing non-debug Nitro launcher."""
import argparse
import hashlib
import json
import os
import time
from contextlib import ExitStack, contextmanager, nullcontext
from pathlib import Path
import subprocess
import sys
import tempfile
import threading
import types
from development_profiles import DISPATCH_REAL,DISPATCH_CLIENTS,FIXTURE_CASES, PROFILES, CHECKPOINT_CLIENTS, PADDED_NOTIFICATION_CLIENT, PREARMED_CLIENT, PREARMED_REAL_CLIENTS, CUT_QUERY_REAL, COVER_CLIENTS, LOCAL_RECEIPT_CLIENTS, CUT_QUERY_CLIENT, CLOSE_BEFORE_OUTPUT, TIMED_POLL_POLICY, staged_policy
from canonical_candidate_profile import FIXED_READER_RECIPIENT, COMPLETION_STAGE_PROFILES, NATIVE_STAGE_PROFILES, FRAMED_PROFILES, JOINED_FRAMED_PROFILES, POSTFORK_PROFILES, UNIFORM_DECODE_PROFILES, UNIFORM_EXCHANGE_PROFILES, PRIVATE_NOTIFICATION_PROFILES, PROFILE, FIXED_ROUND_PROFILES, MEASURED_IMAGES, candidate, public_lifetime_seconds
from blocked_output import FullPipe, StagedOutput, collect_before_eof

HERE = Path(__file__).resolve().parent
SESSION_SECONDS = 900
BASE = HERE.parent / "padded-x86-nitro"
sys.path.insert(0, str(BASE))
import native_client_session as native


def checkpoint_profile(checkpoint, seconds, forwarding_clock, client):
    if seconds is None:
        if client in DISPATCH_CLIENTS:
            raise ValueError("public dispatcher evidence requires a measured cutoff")
        if forwarding_clock:
            raise ValueError("public forwarding clock requires a specified cutoff budget")
        return checkpoint,False
    if checkpoint is not None or client not in (*PREARMED_REAL_CLIENTS,*LOCAL_RECEIPT_CLIENTS) or not 1<=seconds<=210:
        raise ValueError("measured cutoff requires an enrolled client and a public 1..210 second budget")
    return "measure",forwarding_clock is not False


@contextmanager
def framed_prompt_mount(path):
    """Freeze legacy raw input before starting the measured common-refusal host."""
    from trusted_mailbox_epoch import read_preloaded_record
    with path.open("rb") as raw:
        record = read_preloaded_record(raw)
    with tempfile.NamedTemporaryFile(dir="/dev/shm", prefix="v3-prompt-") as staged:
        staged.write(record)
        staged.flush()
        yield Path(staged.name)


@contextmanager
def genuine_retirement_port(directory,output):
    from standby_worker import observe_topology,partition,verify_relay_domains
    cpu,_,relay=partition()
    topology=observe_topology(cpu,relay)
    verify_relay_domains(topology,set(relay))
    # A public receiver for the same one-byte operation in the genuine arm.
    fifo=directory/"eof-retire"
    os.mkfifo(fifo,0o600)
    fd=os.open(fifo,os.O_RDWR)
    receipt={}
    def receive():
        os.sched_setaffinity(0,{cpu})
        value=os.read(fd,1)
        receipt.update(command=int.from_bytes(value,"big"),received_ns=time.monotonic_ns())

    reader=threading.Thread(target=receive)
    reader.start()
    try:
        tid=reader.native_id
        syscall=Path(f"/proc/self/task/{tid}/syscall")
        deadline=time.monotonic()+5
        while reader.is_alive() and time.monotonic()<deadline:
            call=syscall.read_text().split()
            if len(call)==9 and call[0]=="0" and int(call[1],0)==fd and int(call[3],0)==1:
                break
            time.sleep(.001)
        else:
            raise ValueError("genuine retirement reader did not arm before admission")
        if os.sched_getaffinity(tid)!={cpu}:
            raise ValueError("genuine retirement reader affinity differs")
        receipt.update(armed_ns=time.monotonic_ns(),read_bytes=1,reader_cpu=cpu)
        yield ",".join(map(str,relay))
        reader.join(15)
        if receipt.get("command")!=2:
            raise ValueError("genuine retirement receiver did not receive the command")
        receipt["seen_ns"]=time.monotonic_ns()
        (output/"session/reserved-core-topology.json").write_text(json.dumps(topology,indent=2)+"\n")
        (output/"session/eof-retirement-consumed.json").write_text(json.dumps(receipt,indent=2)+"\n")
    finally:
        if reader.is_alive():
            with os.fdopen(os.open(fifo,os.O_WRONLY|os.O_NONBLOCK),"wb",buffering=0) as cancel:
                cancel.write(b"\x00")  # A full FIFO already has a byte for the reader.
            reader.join()
        os.close(fd)


def send_eof_retirement(port,report):
    begin=time.monotonic_ns()
    count=port.write(b"\x02")
    end=time.monotonic_ns()
    if count!=1:
        raise ValueError("incomplete public EOF retirement signal")
    report["eof_retirement"]=dict(begin_ns=begin,end_ns=end,bytes=count)


def observe(client, policy, port, out, read_before_eof=False, hold_writer=False, stage_output=False, stage_jitter=False, stage_public_eof=False, fixture_case=None, consume_recipient=False, public_jitter=False, probe_wakes=False, probe_clock=False, checkpoint=None, checkpoint_queue=False, addressed_reference=None, watch_commit=False, hold_receipt=False, checkpoint_seconds=None, forwarding_clock=None, private_prompt=None, private_read_chunks=False, count_before_wait=False, measure_publication=False, gate_publication=False, sender_exit_read_set=False, immutable_direct_checkpoint=False, reference_checkpoint=None, reference_checkpoint_socket=None, direct_joined_handoff=False, kernel_notification_wait=False, receipt_gated_output=False, canonical_candidate_role=None, candidate_profile=None, addressed_exit_helper=None, private_record=None, owner_admission_helper=None, addressed_exit_sha256=None, upstream_relay_host=None):
    if reference_checkpoint is not None and reference_checkpoint_socket is not None:
        raise ValueError("select one immutable checkpoint source")
    if private_record is not None:
        if candidate_profile not in UNIFORM_DECODE_PROFILES or canonical_candidate_role != "cover" or private_prompt is not None:
            raise ValueError("fixed private file requires the uniform decode cover and one prompt source")
        private_prompt = private_record
    fixed_round_cover = candidate_profile in FIXED_ROUND_PROFILES and canonical_candidate_role == "cover"
    if owner_admission_helper is not None and (not fixed_round_cover or candidate_profile not in UNIFORM_DECODE_PROFILES):
        raise ValueError("admission helper requires the uniform decode cover")
    from addressed_reference import check_exit_selection
    exit_pin = check_exit_selection(addressed_exit_helper, candidate_profile, canonical_candidate_role, addressed_reference, receipt_gated_output)
    framed_genuine = candidate_profile in FRAMED_PROFILES and canonical_candidate_role == "genuine"
    if candidate_profile in FRAMED_PROFILES and addressed_exit_helper is None:
        raise ValueError("framed recipient requires the private decoder")
    if addressed_exit_sha256 is not None and addressed_exit_sha256 != exit_pin:
        raise ValueError("mounted sidecar differs from the launcher selection")

    immutable_direct_checkpoint = fixed_round_cover or immutable_direct_checkpoint or reference_checkpoint is not None or reference_checkpoint_socket is not None
    if candidate_profile is not None and canonical_candidate_role is None:
        raise ValueError("candidate profile requires an explicit candidate role")
    if fixture_case is None:
        fixture_case = "boundary64" if canonical_candidate_role == "genuine" else "hello"
    if fixture_case == "refused65" and (candidate_profile not in UNIFORM_EXCHANGE_PROFILES or canonical_candidate_role != "genuine"):
        raise ValueError("refused65 requires the genuine uniform exchange fixture")
    kernel_notification_wait = kernel_notification_wait or canonical_candidate_role is not None
    private_read_chunks=private_read_chunks or count_before_wait or receipt_gated_output
    public_jitter = public_jitter or probe_wakes or probe_clock
    stage_public_eof = stage_public_eof or consume_recipient or public_jitter
    stage_jitter = stage_jitter or public_jitter
    import capture
    # Clone the reference observer functions with a V3-specific public profile.
    padded = capture.dev.padded
    limits = (1052, 16)
    domain = (b"confined-tee/config/hidden-v3\0one-request\0no-resume\0no-early-data\0"
              b"Noise_NK_25519_ChaChaPoly_SHA256")
    scope = dict(vars(padded), LIMITS=limits,
                 WIDTHS=(*padded.WIDTHS[:4], (1081, 1081), (46, 46), (32, 32)),
                 CONFIGURATION=hashlib.sha256(domain + b"".join(n.to_bytes(4, "big") for n in limits)).digest())
    profile = types.SimpleNamespace(**scope)
    for name in ("check_frames", "check_identity"):
        setattr(profile, name, types.FunctionType(scope[name].__code__, scope))
    capture.dev.padded = profile
    source = native.replace((BASE / "capture.py").read_text(), "time.monotonic()+240", "time.monotonic()+SESSION_SECONDS")
    # Archive trace files by the Popen identity held by this capture. The
    # persisted report also contains the private output and physical read slots.
    summary_write = '    (output/"summary.json").write_text(json.dumps(report,indent=2)+"\\n")'
    source = native.replace(source, summary_write, summary_write + "\n    return child.pid")
    prompt, answer = FIXTURE_CASES[fixture_case]
    source = native.replace(source, '"prompt":"hello"', '"prompt":fixture_prompt')
    source = native.replace(source, 'child.stdin.write(b"hello")', 'child.stdin.write(fixture_prompt.encode())')
    source = native.replace(source, 'stdout!=b"Hello!"', 'stdout!=fixture_answer.encode()')
    context = dict(vars(capture), SESSION_SECONDS=SESSION_SECONDS, fixture_prompt=prompt, fixture_answer=answer)
    fixed_reader=None
    if candidate_profile == FIXED_READER_RECIPIENT:
        from fixed_pipe_reads import DeferredReads
        fixed_reader=DeferredReads(count_before_wait)
    if upstream_relay_host is not None:
        from trusted_client_relay import configure_upstream
        source = configure_upstream(source, context, upstream_relay_host, port)
    actual_client = native.sha(client)
    digest = actual_client
    if canonical_candidate_role is not None:
        from canonical_candidate_profile import select
        digest = select(canonical_candidate_role, actual_client, native.sha(client.with_name("mailbox-encode")),
                        native.sha(policy), checkpoint_seconds, gate_publication, receipt_gated_output,
                        addressed_reference, candidate_profile)
    elif (digest,native.sha(policy)) not in {(p.client,p.policy) for p in PROFILES}:
        raise ValueError("different V3 client")
    if (stage_output or stage_jitter or stage_public_eof or hold_writer) and not staged_policy(native.sha(policy), stage_public_eof):
        raise ValueError("unsupported output writer mode for this policy")
    checkpoint,forwarding_clock = checkpoint_profile(checkpoint,checkpoint_seconds,forwarding_clock,digest)
    if digest in LOCAL_RECEIPT_CLIENTS and not addressed_reference:
        raise ValueError("local-receipt client requires its protected record port")
    if digest in COVER_CLIENTS and fixture_case != "hello":
        raise ValueError("cover transport uses the fixed public hello request")
    if hold_receipt and (digest not in (*PREARMED_REAL_CLIENTS,*LOCAL_RECEIPT_CLIENTS) or checkpoint != "ready"):
        raise ValueError("held receipt fixture requires a genuine or local receipt client and ready checkpoint")
    if watch_commit and (digest not in (*PREARMED_REAL_CLIENTS,*LOCAL_RECEIPT_CLIENTS) or checkpoint != "ready"):
        raise ValueError("commit observation requires a ready genuine or local receipt client")
    if private_prompt is not None and not addressed_reference:
        raise ValueError("private prompt requires an addressed reference")
    if addressed_reference and (digest not in COVER_CLIENTS or checkpoint is None):
        raise ValueError("private reference requires the enrolled cover client")
    if private_read_chunks and (digest not in DISPATCH_CLIENTS or checkpoint_seconds is None):
        raise ValueError("private stream capture requires a measured dispatcher")
    if immutable_direct_checkpoint and (not gate_publication or not addressed_reference
            or digest not in DISPATCH_CLIENTS or Path("/standby-port").is_dir()):
        raise ValueError("immutable direct checkpoint requires a gated addressed dispatcher without a standby worker")
    direct_joined_handoff = direct_joined_handoff or kernel_notification_wait or receipt_gated_output
    if direct_joined_handoff:
        if not gate_publication or digest not in DISPATCH_CLIENTS or (digest in COVER_CLIENTS and not addressed_reference):
            raise ValueError("direct joined handoff requires a gated dispatcher and an addressed cover reference")
        sender_exit_read_set = True
    if sender_exit_read_set and not gate_publication:
        raise ValueError("sender exit read set requires a gated dispatcher")
    if (measure_publication or gate_publication) and (digest not in DISPATCH_CLIENTS or checkpoint_queue):
        raise ValueError("publication measurement requires a dispatcher receiving a notification")
    if checkpoint_queue and (digest not in (PREARMED_CLIENT,DISPATCH_REAL) or checkpoint is None):
        raise ValueError("queue gate requires an enrolled prearmed client")
    if (digest in CHECKPOINT_CLIENTS) != (checkpoint is not None):
        raise ValueError("checkpoint mode and client must agree")
    if checkpoint is not None:
        if checkpoint_queue and digest==DISPATCH_REAL:
            from checkpoint_queue_observer import FullDispatcherObserver as CheckpointObserver
        elif checkpoint_queue:
            from checkpoint_queue_observer import GatedObserver as CheckpointObserver
        elif framed_genuine and candidate_profile in JOINED_FRAMED_PROFILES:
            from checkpoint_observer import JoinedFrameObserver as CheckpointObserver
        elif digest in DISPATCH_CLIENTS:
            from checkpoint_observer import DispatcherObserver as CheckpointObserver
        else:
            from checkpoint_observer import CheckpointObserver
        if addressed_reference:
            from addressed_reference import AddressedReference,LocalReceiptReference,DispatchReceiptReference
            port_type = LocalReceiptReference if digest in LOCAL_RECEIPT_CLIENTS else AddressedReference
            if digest in DISPATCH_CLIENTS:
                from functools import partial
                port_type = partial(DispatchReceiptReference, direct_joined_handoff=direct_joined_handoff)
                if canonical_candidate_role is not None:
                    from candidate_owner_handoff import CandidateOwnerReference
                    def port_type(*args, **kwargs):
                        prompt_path = kwargs.pop("private_prompt")
                        observer = CandidateOwnerReference(*args, encoder=f"/proc/self/fd/{encoder_fd}", encoder_fd=encoder_fd,
                                                      private_prompt=None, prompt_path=prompt_path, candidate_profile=candidate_profile,
                                                      fixed_prompt_file=private_record is not None, pinned_reference=owner_reference, admission_fd=admission_fd, direct_joined_handoff=direct_joined_handoff, **kwargs)
                        if fixed_reader is not None:
                            observer.fixed_reads=fixed_reader
                        observer.addressed_exit_helper = addressed_exit_helper
                        observer.addressed_exit_fd = exit_fd
                        if addressed_exit_helper is not None:
                            observer.addressed_exit_pin = exit_pin
                        return observer
            if private_read_chunks:
                from functools import partial
                port_type=partial(port_type,private_read_chunks=True,count_before_wait=count_before_wait)
            CheckpointObserver = lambda path,seconds,**kw: port_type(path,seconds,addressed_reference,private_prompt=private_prompt,**kw)
        if measure_publication or gate_publication:
            from checkpoint_observer import MeasuredReceiptPublication, ReceiptPublication, PUBLICATION_DELAY_NS
            def measured_observer(*args, **kwargs):
                observer = CheckpointObserver(*args, **kwargs)
                if canonical_candidate_role is not None:
                    observer.env["V3_TRUSTED_CLIENT_ROLE"] = canonical_candidate_role
                    if candidate_profile in FIXED_ROUND_PROFILES:
                        observer.env["V3_NOTIFICATION_CPU"] = str(notification_cpu)
                    if canonical_candidate_role == "cover" and not immutable_direct_checkpoint:
                        from canonical_candidate_profile import ordinary_weights
                        mounted = Path("/candidate-weights.bf16")
                        observer.weights = mounted if mounted.is_file() else ordinary_weights(HERE.parents[1])
                publication = MeasuredReceiptPublication if measure_publication else ReceiptPublication
                observer.public_received = publication(PUBLICATION_DELAY_NS if gate_publication else 0)
                if sender_exit_read_set:
                    observer.use_sender_exit_read_set(both_receipts=candidate_profile in UNIFORM_DECODE_PROFILES)
                if kernel_notification_wait:
                    observer.use_kernel_notification_wait()
                if immutable_direct_checkpoint:
                    observer.immutable_direct_checkpoint = True
                    if weights_path is not None:
                        observer.weights = weights_path
                return observer
        expected = None if checkpoint_seconds is not None else int(checkpoint == "ready")
        context.update(CheckpointObserver=measured_observer if measure_publication or gate_publication else CheckpointObserver, expected=expected, seconds=checkpoint_seconds or (210 if expected and (digest not in COVER_CLIENTS or addressed_reference) else 30))
        if candidate_profile in PRIVATE_NOTIFICATION_PROFILES:
            from functools import partial
            from checkpoint_observer import private_notification
            context["CheckpointObserver"] = partial(private_notification, context["CheckpointObserver"])
        source = native.replace(source, "with subprocess.Popen(",
                                'with CheckpointObserver(output/"readiness.sock", seconds) as signal, subprocess.Popen(env=signal.env, args=')
        source = native.replace(source, "if child.returncode or stdout!=fixture_answer.encode():",
                                """report["readiness"] = signal.result(expected)
                        if child.returncode != int(not report["readiness"]["bit"]) or stdout != (fixture_answer.encode() if report["readiness"]["bit"] else b""):""")
    if digest in (PADDED_NOTIFICATION_CLIENT, *PREARMED_REAL_CLIENTS, *COVER_CLIENTS):
        if digest in (*PREARMED_REAL_CLIENTS, *COVER_CLIENTS):
            from prearmed_trace import entry_watcher
            if digest in DISPATCH_CLIENTS:
                from dispatcher_trace import entry_watcher
                if canonical_candidate_role is not None and candidate_profile in UNIFORM_DECODE_PROFILES:
                    from functools import partial
                    entry_watcher = partial(entry_watcher,sample_request_release=True,
                                            sample_owner_decision=canonical_candidate_role=="cover")
            if digest==CUT_QUERY_REAL:
                from functools import partial
                entry_watcher = partial(entry_watcher,watch_padded=True)
        else:
            from notification_trace import entry_watcher
        context["entry_watcher"] = entry_watcher
        source = native.replace(source, "                child.stdin.write(",
                                "                entry_thread = entry_watcher(child.pid, output, signal.deadline)\n"
                                "                child.stdin.write(")
        source = native.replace(source, 'report["readiness"] = signal.result(expected)',
                                'report["checkpoint_client_pid"] = child.pid\n                        entry_thread.join()\n                        report["readiness"] = signal.result(expected)')
    if checkpoint_seconds is not None:
        source = native.replace(source,'report["checkpoint_client_pid"] = child.pid',
                                'report["checkpoint_seconds"] = seconds\n                        report["checkpoint_client_pid"] = child.pid')
    if forwarding_clock:
        source = native.replace(source,'CheckpointObserver(output/"readiness.sock", seconds)',
                                'CheckpointObserver(output/"readiness.sock", seconds, start_ns=trace.origin_ns)')
        source = native.replace(source,'report["checkpoint_seconds"] = seconds',
                                'report["checkpoint_clock_origin_ns"] = trace.origin_ns\n                        report["checkpoint_seconds"] = seconds')
    if watch_commit:
        from commit_observer import watch
        context["commit_watch"]=watch
        source=native.replace(source,"    trace=local.tcp.Log()","    trace=local.tcp.Log()\n    report['forwarding_origin_ns']=trace.origin_ns")
        source=native.replace(source,"                entry_thread = entry_watcher(",
                              "                worker_exit = commit_watch(child.pid,output,signal.deadline)\n                entry_thread = entry_watcher(")
        source=native.replace(source,"                        entry_thread.join()","                        worker_exit.join()\n                        entry_thread.join()")
    if candidate_profile in FIXED_ROUND_PROFILES and canonical_candidate_role == "genuine":
        from trusted_mailbox_epoch import FIXTURE_PROMPT_RECORDS
        context["fixture_record"] = FIXTURE_PROMPT_RECORDS[fixture_case]
        source = native.replace(source, "child.stdin.write(fixture_prompt.encode())",
                                "child.stdin.write(fixture_record)")
    if digest in COVER_CLIENTS:
        from cover_transport import supply
        context.update(supply=supply, fixture_answer="")
        source = native.replace(source, "                child.stdin.write(fixture_prompt.encode())\n"
                                "                child.stdin.close()\n                child.stdin=None",
                                "                bit_thread = supply(child, output, signal.deadline, expected)")
        source = native.replace(source, "                        entry_thread.join()",
                                "                        bit_thread.join()\n                        entry_thread.join()")
    if addressed_reference:
        from addressed_reference import witness_close
        context["witness_close"] = (partial(witness_close, require_transport=True, traced_masks=fixed_reader is not None)
                                    if canonical_candidate_role is not None else witness_close)
        source = native.replace(source, "bit_thread = supply(child, output, signal.deadline, expected)",
                                "close_thread = witness_close(child.pid, output, signal.deadline)\n"
                                "                bit_thread = supply(child, output, signal.deadline, signal.bit)")
        source = native.replace(source, "dev.forward(local_peer,relay,deadline,data,stream,report)",
                                "dev.forward(local_peer,relay,deadline,data,stream,report)\n"
                                "                            signal.forwarded(report,stream)")
        source = native.replace(source, "                        bit_thread.join()",
                                "                        close_thread.join()\n                        bit_thread.join()")
    if hold_receipt:
        from addressed_reference import hold_forwarding
        context["hold_forwarding"] = hold_forwarding
        source = native.replace(source, "dev.forward(local_peer,relay,deadline,data,stream,report)",
                                "hold_forwarding(relay,signal,report,trace.origin_ns)\n"
                                "                            dev.forward(local_peer,relay,deadline,data,stream,report)")
    if digest in DISPATCH_CLIENTS:
        callback="signal.request_forwarded"
        if digest==DISPATCH_REAL:
            from checkpoint_observer import RequestWake
            context["RequestWake"]=RequestWake
            source=native.replace(source,"with CheckpointObserver(", "with RequestWake() as wake, CheckpointObserver(")
            source=native.replace(source,'report["readiness"] = signal.result(expected)',
                                  'report["request_wake"] = wake.result()\n                        report["readiness"] = signal.result(expected)')
            callback="wake.request_forwarded"
        if not forwarding_clock:
            source=native.replace(source,"    trace=local.tcp.Log()",
                                  "    trace=local.tcp.Log()\n    report['request_trace_origin_ns']=trace.origin_ns")
        source=native.replace(source,"dev.forward(local_peer,relay,deadline,data,stream,report)",
                              f"dev.forward(local_peer,relay,deadline,data,stream,report,request_forwarded={callback})")
    if digest in LOCAL_RECEIPT_CLIENTS:
        source=native.replace(source,"stdin=subprocess.PIPE","stdin=signal.client_end")
        options = []
        if checkpoint_seconds is not None:
            options.append("watch_pending=False")
        if digest==CUT_QUERY_CLIENT:
            options.append("watch_notification=True")
        args = ", ".join(["child","output",*options])
        source=native.replace(source,"supply(child, output, signal.deadline, signal.bit)",f"signal.supply({args})")
    if checkpoint_queue or digest in DISPATCH_CLIENTS:
        enrollment = ("signal.enroll_joined_child(child)" if direct_joined_handoff and digest==DISPATCH_REAL
                      else "signal.enroll_client(child.pid)")
        if canonical_candidate_role is not None:
            from canonical_candidate_profile import record_enrollment
            context["record_candidate"] = lambda output,child,signal: record_enrollment(
                output,child,signal,canonical_candidate_role,encoder_fd,candidate_profile)
            enrollment += "\n                record_candidate(output,child,signal)"
        source = native.replace(source, "                entry_thread = entry_watcher(",
                                f"                {enrollment}\n                entry_thread = entry_watcher(")
    if private_read_chunks:
        from staged_dispatch import StagedDispatch
        context["StagedDispatch"]=StagedDispatch
        source_reader="signal.forward_reader" if digest in COVER_CLIENTS else "None"
        if framed_genuine:
            source_reader = "frame_decoder.stdout"
        if receipt_gated_output:
            source_reader += ",receipt=signal.public_received,receipt_deadline=deadline"
        if receipt_gated_output and canonical_candidate_role is not None and candidate_profile in UNIFORM_DECODE_PROFILES:
            source_reader += ",read_after_close=True"
        if candidate_profile in NATIVE_STAGE_PROFILES:
            source_reader += ",native_stage=True"
        if candidate_profile in COMPLETION_STAGE_PROFILES:
            source_reader += ",completion_only=True"
        if candidate_profile in JOINED_FRAMED_PROFILES:
            source_reader += ",retain_guard=True"
        if framed_genuine and candidate_profile in JOINED_FRAMED_PROFILES:
            source_reader += ",sender_observer=signal"
        if candidate_profile in POSTFORK_PROFILES:
            from staged_dispatch import stage_after_spawn
            context["stage_after_spawn"] = stage_after_spawn
            source = native.replace(source, ") as child:", f") as child, stage_after_spawn(child,signal.deadline,{source_reader}) as retirement:")
        else:
            source=native.replace(source,"as signal, subprocess.Popen(",
                                  f"as signal, StagedDispatch(signal.deadline,{source_reader}) as retirement, subprocess.Popen(")
        source=native.replace(source,'report["readiness"] = signal.result(expected)',
                              'report["writer_retirement"],report["staged_publication"] = retirement.finish()\n                        report["readiness"] = signal.result(expected)')
    if private_read_chunks and digest==DISPATCH_REAL:
        from dispatcher_reads import collect
        source=native.replace(source,"stdout=subprocess.PIPE","stdout=retirement.writer")
        source=native.replace(source,"                child.stdin.write(",
                              "                retirement.writer.close()\n                child.stdin.write(")
        context["collect_dispatch_reads"]=lambda child,deadline,report,reader: collect(child,deadline,report,count_before_wait,reader)
        source=native.replace(source,"child.communicate(timeout=dev.observer._remaining(deadline))",
                              "collect_dispatch_reads(child,deadline,report,retirement.reader)")
        if fixed_reader is not None:
            context["collect_dispatch_reads"]=fixed_reader.collect_child
    elif private_read_chunks and digest in COVER_CLIENTS:
        source=native.replace(source,"stdout,err=child.communicate(timeout=dev.observer._remaining(deadline))",
                              "signal.collect_forwarded(deadline,retirement.reader)\n                        stdout,err=child.communicate(timeout=dev.observer._remaining(deadline))")
    elif read_before_eof:
        if native.sha(policy) != TIMED_POLL_POLICY:
            raise ValueError("private read probe requires the timed-poll policy")
        source = native.replace(source, "child.communicate(timeout=dev.observer._remaining(deadline))",
                                "collect_before_eof(child,local_peer,deadline,report)")
        source = native.replace(source, "                        dev.observer._expect_eof(local_peer,deadline)\n", "")
        context["collect_before_eof"] = collect_before_eof
    elif stage_output or stage_jitter or stage_public_eof:
        source = native.replace(source, "with subprocess.Popen(", "with StagedOutput(deadline) as pipe, subprocess.Popen(")
        source = native.replace(source, "child.communicate(timeout=dev.observer._remaining(deadline))",
                                "pipe.collect(child,local_peer,deadline,report)")
        source = native.replace(source, "                        dev.observer._expect_eof(local_peer,deadline)\n", "")
        source = native.replace(source, "            finally:\n                if child.poll()",
                                "            except BaseException:\n                pipe.pre_eof_failure()\n"
                                "                raise\n            finally:\n                if child.poll()")
        context["StagedOutput"] = lambda deadline: StagedOutput(jitter=stage_jitter, public_eof=stage_public_eof,
                                                               deadline=deadline, consume=consume_recipient, probe_wakes=probe_wakes, probe_clock=probe_clock)
    elif digest in CLOSE_BEFORE_OUTPUT:
        source = native.replace(source, "with subprocess.Popen(", "with FullPipe() as pipe, subprocess.Popen(")
        source = native.replace(source, "stdout=subprocess.PIPE", "stdout=pipe.writer")
        source = native.replace(source, "child.communicate(timeout=dev.observer._remaining(deadline))",
                                "pipe.collect(child,local_peer,deadline,report)")
        source = native.replace(source, "                        dev.observer._expect_eof(local_peer,deadline)\n", "")
        context["FullPipe"] = lambda: FullPipe(hold_writer=hold_writer)
    if framed_genuine:
        from genuine_frame_decoder import private_decoder
        context["open_frame_decoder"] = lambda: private_decoder(addressed_exit_helper, exit_fd, pin=exit_pin)
        source = native.replace(source,"with RequestWake() as wake", "with open_frame_decoder() as frame_decoder, RequestWake() as wake")
        source = native.replace(source, "env=signal.env, args=", "env=dict(signal.env, V3_PRIVATE_FRAME_FD=str(frame_decoder.stdin.fileno())), pass_fds=(frame_decoder.stdin.fileno(),), args=")
        source = native.replace(source, "stdout=retirement.writer", "stdout=subprocess.PIPE")
        source = native.replace(source, "retirement.writer.close()", "frame_decoder.stdin.close()")
        source = native.replace(source, 'if child.returncode != int(not report["readiness"]["bit"])',
            'report["genuine_frame_decoder"] = frame_decoder_result(frame_decoder,deadline)\n'
            '                        if child.returncode != 0 or (not report["readiness"]["bit"] and report["genuine_frame_decoder"]["status"] != 65) or (stdout and report["genuine_frame_decoder"]["status"] != 0)')
        from genuine_frame_decoder import decoder_result
        context["frame_decoder_result"] = lambda child,deadline: decoder_result(child,deadline,pin=exit_pin)
    if candidate_profile in JOINED_FRAMED_PROFILES and canonical_candidate_role == "cover":
        source = native.replace(source, 'child.returncode != int(not report["readiness"]["bit"])',
                                'child.returncode != 0')
    placement=None
    if digest in DISPATCH_CLIENTS and addressed_reference and Path("/standby-port").is_dir():
        from standby_worker import observe_collector
        placement=observe_collector(out.parent)
        eof="                        dev.observer._expect_eof(local_peer,deadline)"
        source=native.replace(source,eof+"\n","")
        source=native.replace(source,"                        close_thread.join()",
                              eof+"\n                        report['public_eof_before_private_join_ns']=time.monotonic_ns()\n"
                              "                        close_thread.join()")
    retirement=Path("/standby-port/eof-retire")
    anchor_path=Path("/standby-port/cleanup-eof")
    scheduled=anchor_path.exists()
    if digest==DISPATCH_REAL and (retirement.exists() or scheduled) and (out.parent/"listening-relay.json").is_file():
        from standby_worker import observe_collector
        placement=observe_collector(out.parent)
    if (retirement.exists() or scheduled) and (placement is not None or digest==DISPATCH_REAL):
        join="                        close_thread.join()"
        anchor="private_join_entry_ns"
        if digest==DISPATCH_REAL:
            join="                        entry_thread.join()"
            anchor="post_eof_join_entry_ns"
            eof="                        dev.observer._expect_eof(local_peer,deadline)"
            source=native.replace(source,eof+"\n","")
            source=native.replace(source,join,eof+"\n                        report['public_eof_ns']=time.monotonic_ns()\n"+join)
        source=native.replace(source,join,
                              "                        send_eof_retirement(retire_port,report)\n"
                              f"                        report[{anchor!r}]=time.monotonic_ns()\n"+join)
        port_context=os.fdopen(os.open(anchor_path if scheduled else retirement,os.O_WRONLY|os.O_NONBLOCK),"wb",buffering=0)
    else:
        port_context=nullcontext(None)
    shadow_grant=scheduled and digest==DISPATCH_REAL
    if shadow_grant:
        source=native.replace(source,"with RequestWake() as wake","with RequestWake(grant_fd=grant_fd) as wake")
    grant_context=(os.fdopen(os.open("/standby-port/grant",os.O_WRONLY|os.O_NONBLOCK),"wb",buffering=0)
                   if shadow_grant else nullcontext(None))
    if direct_joined_handoff:
        source=native.replace(source,'report["readiness"] = signal.result(expected)',
                              'report["readiness"] = dict(signal.result(expected), joined_handoff="direct-slot-v1")')
    if fixed_reader is not None:
        from fixed_pipe_reads import defer_formatting
        source=defer_formatting(source,canonical_candidate_role)
        context["fixed_reader"]=fixed_reader
    model_context = nullcontext(reference_checkpoint)
    if reference_checkpoint_socket is not None:
        from checkpoint_socket import received_checkpoint
        model_context = received_checkpoint(reference_checkpoint_socket)
    elif fixed_round_cover and reference_checkpoint is None:
        from canonical_candidate_profile import fixed_round_checkpoint
        model_context = fixed_round_checkpoint()
    encoder_context = nullcontext()
    if canonical_candidate_role is not None:
        pins = candidate(candidate_profile)
        from mailbox_placement import sealed_image
        encoder_context = sealed_image(client.with_name("mailbox-encode"), pins.encoder_bytes, pins.encoder, "candidate-encoder")
    admission_image = nullcontext(None)
    if owner_admission_helper is not None:
        from candidate_owner_handoff import ADMISSION_BYTES, ADMISSION_SHA256, sealed_reference
        admission_image = sealed_reference(owner_admission_helper, ADMISSION_BYTES, ADMISSION_SHA256)
    owner_image = nullcontext(None)
    if canonical_candidate_role == "cover" and candidate_profile in UNIFORM_DECODE_PROFILES:
        from candidate_owner_handoff import pinned_owner_reference
        owner_image = pinned_owner_reference(addressed_reference, candidate_profile)
    exit_image = nullcontext(None)
    if addressed_exit_helper is not None and candidate_profile in UNIFORM_DECODE_PROFILES:
        from addressed_reference import sealed_exit_helper
        exit_image = sealed_exit_helper(addressed_exit_helper, exit_pin)
    with (port_context as retire_port, grant_context as grant_port, model_context as weights_path,
          encoder_context as encoder_fd, owner_image as owner_reference, admission_image as admission_fd,
          exit_image as exit_fd):
        if shadow_grant:
            context["grant_fd"]=grant_port.fileno()
        from scheduled_retirement import announce_eof
        context.update(retire_port=retire_port,send_eof_retirement=announce_eof if scheduled else send_eof_retirement)
        exec(compile(source, str(BASE / "capture.py"), "exec"), context)
        if candidate_profile in FIXED_ROUND_PROFILES:
            from standby_worker import partition
            available = os.sched_getaffinity(0)
            notification_cpu, siblings, _ = partition(available)
            os.sched_setaffinity(0, available.difference(siblings))
            try:
                pid = context["capture"](client, policy, port, out, client_sha256=actual_client, launcher=())
            finally:
                os.sched_setaffinity(0, available)
        else:
            pid = context["capture"](client, policy, port, out, client_sha256=actual_client, launcher=())
    if placement is not None:
        (out/"relay-placement.json").write_text(json.dumps(placement,indent=2)+"\n")
    if digest == PADDED_NOTIFICATION_CLIENT:
        filename = f"checkpoint.sleep.{pid}"
        (out / filename).write_bytes((out.parent / filename).read_bytes())
    if digest in (*PREARMED_REAL_CLIENTS, *COVER_CLIENTS):
        from prearmed_trace import archive
        archive(out.parent / f"checkpoint.timer.{pid}", out)
        worker=None
        if digest in DISPATCH_CLIENTS:
            from dispatcher_trace import archive as archive_dispatcher
            worker=archive_dispatcher(out,pid)
        if digest in COVER_CLIENTS:
            from cover_transport import archive_worker
            archive_worker(out.parent,out,pid if checkpoint_seconds is not None else None,worker,
                           traced_masks=candidate_profile==FIXED_READER_RECIPIENT)


def launch(bundle, client, out, cut_receipt=False, read_before_eof=False, hold_writer=False, stage_output=False, stage_jitter=False, stage_public_eof=False, fixture_case=None, response_half_close=False, consume_recipient=False, public_jitter=False, trace_public_wakes=False, probe_wakes=False, probe_clock=False, checkpoint=None, checkpoint_queue=False, addressed_reference=None, watch_commit=False, hold_receipt=False, checkpoint_seconds=None, forwarding_clock=None, private_prompt=None, private_read_chunks=False, standby_worker=None,require_disjoint_domains=False,eof_retirement=False,scheduled_retirement=False,public_grant=None,grant_delay_ms=0,count_before_wait=False, measure_publication=False, gate_publication=False, sender_exit_read_set=False, immutable_direct_checkpoint=False, reference_checkpoint=None, direct_joined_handoff=False, kernel_notification_wait=False, receipt_gated_output=False, canonical_candidate_role=None, candidate_relay=None, candidate_profile=None, observe_enclave_departure=False, campaign=None, addressed_exit_helper=None, private_record=None, owner_admission_helper=None):
    from canonical_candidate_profile import COMMON_REFUSAL_RECIPIENT
    use_adjacent_gate = False
    if addressed_exit_helper is None and candidate_profile in FRAMED_PROFILES:
        from addressed_reference import framed_gate
        addressed_exit_helper = client.with_name(framed_gate(candidate_profile)[0])
    if (addressed_exit_helper is None and candidate_profile == COMMON_REFUSAL_RECIPIENT
            and canonical_candidate_role == "cover" and addressed_reference and receipt_gated_output):
        adjacent = client.with_name("v3-addressed-gate")
        if adjacent.is_file():
            addressed_exit_helper = adjacent
            use_adjacent_gate = True
    if owner_admission_helper is None and canonical_candidate_role == "cover" and candidate_profile in UNIFORM_DECODE_PROFILES:
        adjacent = client.with_name("v3-owner-admission")
        if adjacent.exists():
            owner_admission_helper = adjacent
    if campaign is not None:
        from audit_campaign import complete_candidate, reserve
        reservation = reserve(campaign, canonical_candidate_role, out, candidate_profile=PROFILE if candidate_profile is None else candidate_profile)
    frame_raw_prompt = (candidate_profile in (COMMON_REFUSAL_RECIPIENT, *FRAMED_PROFILES) and canonical_candidate_role == "cover"
                        and private_prompt is not None and private_record is None)
    if private_record is not None:
        if candidate_profile not in UNIFORM_DECODE_PROFILES or canonical_candidate_role != "cover" or private_prompt is not None:
            raise ValueError("fixed private file requires the uniform decode cover and one prompt source")
        private_prompt = private_record
    fixed_round_cover = candidate_profile in FIXED_ROUND_PROFILES and canonical_candidate_role == "cover"
    if owner_admission_helper is not None and (not fixed_round_cover or candidate_profile not in UNIFORM_DECODE_PROFILES):
        raise ValueError("admission helper requires the uniform decode cover")
    if addressed_exit_helper is not None:
        from addressed_reference import GATED_EXIT, GATED_IMAGES, check_exit_selection
        exit_pin = check_exit_selection(addressed_exit_helper, candidate_profile, canonical_candidate_role, addressed_reference, receipt_gated_output)
        if use_adjacent_gate and exit_pin != GATED_EXIT:
            raise ValueError("adjacent receipt gate differs from the enrolled executable")

    immutable_direct_checkpoint = fixed_round_cover or immutable_direct_checkpoint or reference_checkpoint is not None
    if candidate_profile is not None and canonical_candidate_role is None:
        raise ValueError("candidate profile requires an explicit candidate role")
    if observe_enclave_departure and public_lifetime_seconds(candidate_profile) is None:
        raise ValueError("departure observation requires the public lifetime profile")
    if fixture_case is None:
        fixture_case = "boundary64" if canonical_candidate_role == "genuine" else "hello"
    if fixture_case == "refused65" and (candidate_profile not in UNIFORM_EXCHANGE_PROFILES or canonical_candidate_role != "genuine"):
        raise ValueError("refused65 requires the genuine uniform exchange fixture")
    kernel_notification_wait = kernel_notification_wait or canonical_candidate_role is not None
    private_read_chunks=private_read_chunks or count_before_wait or receipt_gated_output
    public_jitter = public_jitter or probe_wakes or probe_clock
    stage_public_eof = stage_public_eof or consume_recipient or public_jitter
    stage_jitter = stage_jitter or public_jitter
    if candidate_relay is not None and canonical_candidate_role is None:
        raise ValueError("explicit relay selection requires a canonical candidate role")
    digest = native.sha(client)
    if canonical_candidate_role is not None:
        from canonical_candidate_profile import select
        from addressed_reference import reference_allowed, WEIGHTS
        digest = select(canonical_candidate_role, digest, native.sha(client.with_name("mailbox-encode")),
                        native.sha(bundle/"client-policy.json"), checkpoint_seconds,
                        gate_publication, receipt_gated_output, addressed_reference, candidate_profile)
        if native.sha(bundle/"service.eif") != candidate(candidate_profile).image:
            raise ValueError("different canonical candidate EIF")
        if addressed_reference and not reference_allowed(native.sha(addressed_reference), candidate_profile):
            raise ValueError("different canonical candidate reference")
        candidate_weights = None
        if canonical_candidate_role == "cover" and not immutable_direct_checkpoint:
            from canonical_candidate_profile import ordinary_weights
            candidate_weights = ordinary_weights(HERE.parents[1])
            if native.sha(candidate_weights) != WEIGHTS:
                raise ValueError("different ordinary canonical candidate checkpoint")
        if standby_worker is not None:
            raise ValueError("canonical candidate capture uses direct addressed computation")
        from mailbox_placement import image_pins
        if candidate_relay is None:
            candidate_relay = HERE.parents[1]/"target/x86-nitro-test.oJT3D6zM/aws-6.6/nitro-relay"
        if native.sha(candidate_relay) != image_pins()["relay"]:
            raise ValueError("different canonical candidate relay")
        if os.uname().machine != "x86_64":
            raise ValueError("canonical candidate capture requires a native x86-64 Nitro host")
    checkpoint,forwarding_clock = checkpoint_profile(checkpoint,checkpoint_seconds,forwarding_clock,digest)
    if digest in LOCAL_RECEIPT_CLIENTS and not addressed_reference:
        raise ValueError("local-receipt client requires its protected record port")
    if digest in COVER_CLIENTS and fixture_case != "hello":
        raise ValueError("cover transport uses the fixed public hello request")
    if hold_receipt and (digest not in (*PREARMED_REAL_CLIENTS,*LOCAL_RECEIPT_CLIENTS) or checkpoint != "ready"):
        raise ValueError("held receipt fixture requires a genuine or local receipt client and ready checkpoint")
    if watch_commit and (digest not in (*PREARMED_REAL_CLIENTS,*LOCAL_RECEIPT_CLIENTS) or checkpoint != "ready"):
        raise ValueError("commit observation requires a ready genuine or local receipt client")
    if eof_retirement and standby_worker is None and digest!=DISPATCH_REAL:
        raise ValueError("EOF retirement requires a standby worker or genuine dispatcher")
    if require_disjoint_domains and standby_worker is None:
        raise ValueError("disjoint domain placement requires a standby worker")
    shadow=scheduled_retirement and digest==DISPATCH_REAL
    if scheduled_retirement and public_grant is None:
        public_grant="grant"
    if public_grant is not None or grant_delay_ms:
        from public_grant import policy
        if not scheduled_retirement or public_grant is None:
            raise ValueError("public grant policy requires a scheduled reservation and terminal host choice")
        plan=policy(public_grant,grant_delay_ms)
    if scheduled_retirement and (standby_worker is None or eof_retirement):
        raise ValueError("scheduled cleanup requires its own reserved worker and command mode")
    if standby_worker is not None and not shadow and (digest not in DISPATCH_CLIENTS or not addressed_reference or private_prompt is None):
        raise ValueError("standby worker requires an addressed dispatcher cover and bounded prompt")
    if private_prompt is not None and not addressed_reference:
        raise ValueError("private prompt requires an addressed reference")
    if addressed_reference and (digest not in COVER_CLIENTS or checkpoint is None):
        raise ValueError("private reference requires the enrolled cover client")
    if private_read_chunks and (digest not in DISPATCH_CLIENTS or checkpoint_seconds is None):
        raise ValueError("private stream capture requires a measured dispatcher")
    if immutable_direct_checkpoint and (not gate_publication or not addressed_reference
            or digest not in DISPATCH_CLIENTS or standby_worker is not None):
        raise ValueError("immutable direct checkpoint requires a gated addressed dispatcher without a standby worker")
    direct_joined_handoff = direct_joined_handoff or kernel_notification_wait or receipt_gated_output
    if direct_joined_handoff:
        if not gate_publication or digest not in DISPATCH_CLIENTS or (digest in COVER_CLIENTS and not addressed_reference):
            raise ValueError("direct joined handoff requires a gated dispatcher and an addressed cover reference")
        sender_exit_read_set = True
    if sender_exit_read_set and not gate_publication:
        raise ValueError("sender exit read set requires a gated dispatcher")
    if (measure_publication or gate_publication) and (digest not in DISPATCH_CLIENTS or checkpoint_queue):
        raise ValueError("publication measurement requires a dispatcher receiving a notification")
    if checkpoint_queue and (digest not in (PREARMED_CLIENT,DISPATCH_REAL) or checkpoint is None):
        raise ValueError("queue gate requires an enrolled prearmed client")
    if (digest in CHECKPOINT_CLIENTS) != (checkpoint is not None):
        raise ValueError("checkpoint mode and client must agree")
    if canonical_candidate_role is None and (native.sha(bundle / "service.eif"), digest, native.sha(bundle / "client-policy.json")) not in PROFILES:
        raise ValueError("different V3 development build")
    if (read_before_eof or hold_writer or stage_output or stage_jitter or stage_public_eof) and not staged_policy(native.sha(bundle / "client-policy.json"), stage_public_eof):
        raise ValueError("unsupported private pipe mode for this policy")
    observer_mode = ""
    if checkpoint_seconds is not None:
        observer_mode = f"'--checkpoint-seconds','{checkpoint_seconds}',"
    elif checkpoint is not None:
        observer_mode = "'--checkpoint'," + repr(checkpoint) + ","
    elif read_before_eof:
        observer_mode = "'--read-before-eof',"
    elif probe_clock:
        observer_mode = "'--probe-clock',"
    elif probe_wakes:
        observer_mode = "'--probe-wakes',"
    elif public_jitter:
        observer_mode = "'--public-eof-jitter',"
    elif consume_recipient:
        observer_mode = "'--consume-recipient',"
    elif stage_public_eof:
        observer_mode = "'--stage-public-eof',"
    elif stage_jitter:
        observer_mode = "'--stage-jitter',"
    elif stage_output:
        observer_mode = "'--stage-output',"
    elif hold_writer:
        observer_mode = "'--hold-writer',"
    if candidate_profile is not None:
        observer_mode += "'--candidate-profile'," + repr(candidate_profile) + ","
    if canonical_candidate_role is not None:
        observer_mode += "'--canonical-candidate-role'," + repr(canonical_candidate_role) + ","
    if checkpoint_seconds is not None:
        observer_mode += "'--forwarding-clock'," if forwarding_clock else "'--observer-clock',"
    if gate_publication:
        observer_mode += "'--gate-publication',"
    if receipt_gated_output:
        observer_mode += "'--receipt-gated-output',"
    if kernel_notification_wait:
        observer_mode += "'--kernel-notification-wait',"
    if direct_joined_handoff:
        observer_mode += "'--direct-joined-handoff',"
    if sender_exit_read_set:
        observer_mode += "'--sender-exit-read-set',"
    if immutable_direct_checkpoint:
        observer_mode += "'--immutable-direct-checkpoint','--reference-checkpoint-socket','/checkpoint-port/checkpoint.sock',"
    if measure_publication:
        observer_mode += "'--measure-publication',"
    if count_before_wait:
        observer_mode += "'--count-before-wait',"
    elif private_read_chunks:
        observer_mode += "'--private-read-chunks',"
    if checkpoint_queue:
        observer_mode += "'--checkpoint-queue',"
    if hold_receipt:
        observer_mode += "'--hold-receipt',"
    if watch_commit:
        observer_mode += "'--watch-commit',"
    if owner_admission_helper is not None:
        observer_mode += "'--owner-admission-helper','/owner-admission',"
    if addressed_exit_helper is not None:
        observer_mode += f"'--addressed-exit-helper','/addressed-exit','--addressed-exit-sha256',{exit_pin!r},"
    if addressed_reference:
        observer_mode += "'--addressed-reference','/reference',"
    if private_record is not None or frame_raw_prompt:
        observer_mode += "'--private-record','/private-input',"
    elif private_prompt is not None:
        observer_mode += "'--private-prompt','/private-input',"
    prompt, _ = FIXTURE_CASES[fixture_case]
    source = (BASE / "host_capture.py").read_text()
    if canonical_candidate_role is not None:
        from canonical_candidate_profile import ENCLAVE_NAME
        # The same public name must be independent of the private output path.
        # Retain its reservation until cleanup even if nitro-cli returns no id.
        lock_address = b"\0" + ENCLAVE_NAME.encode("ascii")
        source = native.replace(source, "out.mkdir()", "candidate_guard=socket.socket(socket.AF_UNIX,socket.SOCK_DGRAM)\n"
                                f"candidate_guard.bind({lock_address!r})\nlaunch_attempted=False\nout.mkdir()")
        source = native.replace(source, "    launch=nitro(", "    launch_attempted=True\n    launch=nitro(")
        source = native.replace(source, "'--enclave-name','fv-zdr-local-'+out.name", "'--enclave-name'," + repr(ENCLAVE_NAME))
        source = native.replace(source, "        if enclave_id is None:", "        if enclave_id is None and launch_attempted:")
        source = native.replace(source, "row.get('EnclaveName')=='fv-zdr-local-'+out.name",
                                "row.get('EnclaveName')==" + repr(ENCLAVE_NAME))
        if candidate_weights is not None:
            source = native.replace(source,"'-w','/work'","'-v',"+repr(str(candidate_weights)+":/candidate-weights.bf16:ro")+",'-w','/work'")
        source = native.replace(source, "relay=root/'target/x86-nitro-test.oJT3D6zM/aws-6.6/nitro-relay'",
                                "relay=Path(" + repr(str(candidate_relay.resolve(strict=True))) + ")")

    if observe_enclave_departure:
        source = native.replace(source, "    launch=nitro(", "    report['departure_launch_ns']=time.monotonic_ns()\n    launch=nitro(")
        source = native.replace(source, "    report['running']=enclaves()",
                                "    query_start=time.monotonic_ns()\n    report['running']=enclaves()\n"
                                "    report['departure_running_query_ns']=[query_start,time.monotonic_ns()]")
        source = native.replace(source, "\nexcept Exception as exc:",
                                f"\n    sys.path.insert(0,{str(HERE)!r})\n    from enclave_departure import observe\n"
                                "    if report['passed']:\n"
                                "        report['passed']=False\n"
                                "        report['departure_observation']=observe(enclaves,enclave_id,report['departure_launch_ns'])\n"
                                "        report['passed']=True\nexcept Exception as exc:")

    for old, new in (
            ("'prompt':'hello'", "'prompt':" + repr(prompt)),
            ("additional_pages=262 if cut else 512", "additional_pages=262"),
            ("memory_mib=4620 if cut else 5120", "memory_mib=4620"),
            ("'/tmp/v2-replay/measured-client:/client:ro'", repr(str(client.resolve()) + ":/client:ro")),
            ("'proof/padded-x86-nitro/capture.py',", "'proof/v3-oblivious-inference/session.py','observe'," +
             observer_mode + "'--fixture-case'," + repr(fixture_case) + ","),
            ("text=True,timeout=300", "text=True,timeout=960")):
        source = native.replace(source, old, new)
    if (checkpoint_seconds is not None and candidate_profile not in JOINED_FRAMED_PROFILES
            and not (candidate_profile in FRAMED_PROFILES and canonical_candidate_role == "genuine")):
        source = native.replace(source, "check['client_exit']==0", "check['client_exit']==int(not check['readiness']['bit'])")
    if checkpoint == "miss":
        source = native.replace(source, "check['client_exit']==0", "check['client_exit']==1")
    if digest == PADDED_NOTIFICATION_CLIENT:
        source = native.replace(source, "'fv-zdr-v2-cose-proof:local','python3',",
                                "'-v','/usr/bin/strace:/tracer:ro','-v','/usr/lib64:/tracer-lib:ro',"
                                "'fv-zdr-v2-cose-proof:local','/tracer-lib/ld-linux-x86-64.so.2',"
                                "'--library-path','/tracer-lib','/tracer','-ff','-qq','-o','/result/checkpoint.sleep',"
                                "'-e','trace=clock_nanosleep','python3',")
    if digest in (*PREARMED_REAL_CLIENTS, *COVER_CLIENTS):
        source = native.replace(source, "'fv-zdr-v2-cose-proof:local','python3',",
                                "'-v','/usr/bin/strace:/tracer:ro','-v','/usr/lib64:/tracer-lib:ro',"
                                "'fv-zdr-v2-cose-proof:local','/tracer-lib/ld-linux-x86-64.so.2',"
                                "'--library-path','/tracer-lib','/tracer','-ff','-qq','-o','/result/checkpoint.timer',"
                                "'-e','trace=clock_nanosleep,timerfd_create,timerfd_settime,clone,clone3,read,close,sendto',"
                                "'-e','raw=read,sendto','python3',")
    if gate_publication and digest in DISPATCH_CLIENTS:
        source = native.replace(source, "clock_nanosleep,timerfd_create", "recvmsg,poll,ppoll,clock_nanosleep,timerfd_create")
    if sender_exit_read_set:
        source = native.replace(source, "recvmsg,poll,ppoll,", "recvmsg,poll,ppoll,pselect6,")
    if kernel_notification_wait:
        source = native.replace(source, "recvmsg,poll,ppoll,pselect6,", "recvmsg,poll,ppoll,select,pselect6,")
    if (checkpoint_queue and digest!=DISPATCH_REAL) or (eof_retirement and digest==DISPATCH_REAL):
        source = native.replace(source, "clone3,read,close,sendto", "clone3,read,close,sendto,write")
        source = native.replace(source, "raw=read,sendto", "raw=read,sendto,write")
    if digest in COVER_CLIENTS:
        source = native.replace(source, "clone3,read,close,sendto", "clone3,read,close,sendto,recvfrom,write")
        source = native.replace(source, "raw=read,sendto", "raw=read,sendto,recvfrom,write")
    if direct_joined_handoff:
        # Keep all captured output arguments raw, including buffers and iovecs.
        extra = "sendmsg,sendmmsg,writev,"
        if digest not in COVER_CLIENTS and not eof_retirement:
            extra += "write,"
        source = native.replace(source, "trace=recvmsg,", "trace=exit,exit_group," + extra + "recvmsg,")
        source = native.replace(source, "raw=read,sendto", "raw=" + extra + "read,sendto")
    if canonical_candidate_role is not None and candidate_profile in UNIFORM_DECODE_PROFILES:
        source = native.replace(source, "timerfd_settime,clone,clone3",
                                "timerfd_settime,pipe2,fcntl,clone,clone3")
    if candidate_profile == FIXED_READER_RECIPIENT:
        source=native.replace(source,"trace=exit,exit_group,","trace=rt_sigprocmask,restart_syscall,clock_gettime,ioctl,exit,exit_group,")
    if addressed_exit_helper is not None and exit_pin in GATED_IMAGES:
        source = native.replace(source, "pipe2,fcntl,clone,clone3", "pipe2,fcntl,fork,vfork,clone,clone3")
    if canonical_candidate_role is not None:
        helper = client.with_name("mailbox-encode").resolve(strict=True)
        source = native.replace(source, "'-v','/usr/bin/strace:/tracer:ro'",
                                "'-v'," + repr(str(helper)+":/mailbox-encode:ro") + ",'-v','/usr/bin/strace:/tracer:ro'")
    if owner_admission_helper is not None:
        source = native.replace(source, "'-v','/usr/bin/strace:/tracer:ro'",
                                "'-v'," + repr(str(owner_admission_helper.resolve(strict=True))+":/owner-admission:ro") +
                                ",'-v','/usr/bin/strace:/tracer:ro'")
    if addressed_exit_helper is not None:
        source = native.replace(source, "'-v','/usr/bin/strace:/tracer:ro'",
                                "'-v'," + repr(str(addressed_exit_helper.resolve())+":/addressed-exit:ro") +
                                ",'-v','/usr/bin/strace:/tracer:ro'")
    if addressed_reference:
        source = native.replace(source, "'-v','/usr/bin/strace:/tracer:ro'",
                                "'-v'," + repr(str(addressed_reference.resolve())+":/reference:ro") +
                                ",'-v','/usr/bin/strace:/tracer:ro'")
    if private_prompt is not None and standby_worker is None:
        mount = "framed_input_mount" if frame_raw_prompt else repr(str(private_prompt.resolve(strict=True))+":/private-input:ro")
        source = native.replace(source, "'-v','/usr/bin/strace:/tracer:ro'",
                                "'-v'," + mount + ",'-v','/usr/bin/strace:/tracer:ro'")
    if trace_public_wakes:
        if not public_jitter:
            raise ValueError("wake tracing requires the public EOF grid")
        # Use the x86 fixture host's strace and its own loader. The observer
        # and its child retain the container's normal library search path.
        source = native.replace(source, "'fv-zdr-v2-cose-proof:local','python3',",
                                "'-v','/usr/bin/strace:/tracer:ro','-v','/usr/lib64:/tracer-lib:ro',"
                                "'fv-zdr-v2-cose-proof:local','/tracer-lib/ld-linux-x86-64.so.2',"
                                "'--library-path','/tracer-lib','/tracer','-qq','-o','/result/wakes.trace',"
                                "'-e','trace=clock_nanosleep,write,close','-e','raw=write','python3',")
        if probe_clock:
            source = native.replace(source, "'-v','/usr/bin/strace:/tracer:ro'",
                                    "'-e','V3_CLOCK_READER_TRACE=/result/clock-reader.trace',"
                                    "'-v','/usr/bin/strace:/tracer:ro'")
        if probe_wakes:
            source = native.replace(source, "trace=clock_nanosleep,write,close",
                                    "trace=clock_nanosleep,write,close,ioctl,poll")
    with tempfile.TemporaryDirectory() as temp:
        if response_half_close:
            if cut_receipt:
                raise ValueError("select one interruption")
            (Path(temp) / "response_half_close.py").write_bytes((HERE / "response_half_close.py").read_bytes())
            source = native.replace(source, "from receipt_cut import proxy", "from response_half_close import proxy")
            source = native.replace(source, "proxy(port) if cut", 'proxy(port,out/"half-close.json") if cut')
            source = native.replace(source, "report['forwarded_receipt_bytes']=35", "report['forwarded_receipt_bytes']=0")
        elif cut_receipt:
            proxy = (BASE / "receipt_cut.py").read_text()
            proxy = native.replace(proxy, "48,48,16421,61470", "48,48,1081,46")
            proxy = proxy.replace("timeout=180", "timeout=900").replace("settimeout(180)", "settimeout(900)")
            proxy = native.replace(proxy, "timeout=190", "timeout=920")
            (Path(temp) / "v3_receipt_cut.py").write_text(proxy)
            source = native.replace(source, "from receipt_cut import proxy", "from v3_receipt_cut import proxy")
        host = Path(temp) / "host.py"
        resources=nullcontext(None)
        if standby_worker is not None:
            from standby_worker import reserve
            port_dir=Path(temp)/"standby"
            port_dir.mkdir(mode=0o700)
            if public_grant is not None:
                (port_dir/"grant-policy.json").write_text(json.dumps(plan))
            input_path=private_prompt
            if shadow:
                input_path=Path(temp)/"public-shadow-input"
                input_path.write_bytes(b"hello")
            resources=reserve(port_dir,standby_worker,input_path,out,require_disjoint_domains,eof_retirement,scheduled_retirement,shadow)
        elif eof_retirement:
            port_dir=Path(temp)/"public-retirement"
            port_dir.mkdir(mode=0o700)
            resources=genuine_retirement_port(port_dir,out)
        with ExitStack() as retained:
            if frame_raw_prompt:
                input_mount = retained.enter_context(framed_prompt_mount(private_prompt))
                source = "framed_input_mount = " + repr(str(input_mount)+":/private-input:ro") + "\n" + source
            if immutable_direct_checkpoint:
                from checkpoint_socket import offer_checkpoint
                weights = reference_checkpoint if reference_checkpoint is not None else HERE.parents[1]/".tools/qwen3/weights.bf16"
                model_directory = Path(temp)/"checkpoint-port"
                if fixed_round_cover and reference_checkpoint is None:
                    from canonical_candidate_profile import fixed_round_checkpoint
                    weights = retained.enter_context(fixed_round_checkpoint())
                retained.enter_context(offer_checkpoint(weights, model_directory))
                source = native.replace(source,"'-w','/work'", "'-v'," + repr(str(model_directory)+":/checkpoint-port:ro") + ",'-w','/work'")
            with resources as relay_cpus:
                if relay_cpus is not None:
                    source=native.replace(source,"        command = [",
                                          f"        sys.path.insert(0,{str(HERE)!r})\n"
                                          "        from standby_worker import observe_listening_relay\n"
                                          f"        observe_listening_relay(out,{relay_cpus!r})\n        command = [")
                    if private_prompt is not None and private_prompt.resolve().is_relative_to(HERE.parents[1]):
                        hidden=private_prompt.resolve().relative_to(HERE.parents[1])
                        source=native.replace(source,"'-w','/work'","'-v',"+repr("/dev/null:/work/"+str(hidden)+":ro")+",'-w','/work'")
                    source=native.replace(source,"'--network','host'","'--cpuset-cpus',"+repr(relay_cpus)+
                                          ",'-v',"+repr(str(port_dir)+":/standby-port")+",'--network','host'")
                host.write_text(f"import sys\nsys.path.insert(0,{str(BASE)!r})\n" + source)
                prefix=["taskset","-c",relay_cpus] if relay_cpus is not None else []
                subprocess.run([*prefix,sys.executable,"-B",host,bundle.resolve(),out.resolve(),
                                *(["--cut-receipt"] if cut_receipt or response_half_close else [])], cwd=HERE.parents[1],check=True)
            if direct_joined_handoff:
                from direct_joined_trace import extract
                evidence = extract(out)
                (out / "session/direct-joined-trace.json").write_text(json.dumps(evidence, indent=2) + "\n")
    if campaign is not None:
        complete_candidate(campaign, out, reservation)



if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cmds = cli.add_subparsers(dest="action", required=True)
    for cmd, names in (("launch", ("bundle", "client", "out")), ("observe", ("client", "policy", "port", "out"))):
        parser = cmds.add_parser(cmd)
        parser.add_argument("--fixture-case", choices=FIXTURE_CASES,
                            help="public transport input (canonical genuine defaults to boundary64, other arms to hello)")
        mode = parser.add_mutually_exclusive_group()
        clock_group = parser.add_mutually_exclusive_group()
        clock_group.add_argument("--forwarding-clock",action="store_true",default=None)
        clock_group.add_argument("--observer-clock",action="store_false",dest="forwarding_clock",default=None)
        parser.add_argument("--candidate-profile", choices=(PROFILE, *MEASURED_IMAGES),
                            help="select the exact client, encoder, service image and policy for both roles")
        parser.add_argument("--canonical-candidate-role", choices=("genuine","cover"),
                            help="select the pinned x86 shared client and sibling encoder for a fresh gated capture")
        parser.add_argument("--gate-publication", action="store_true",
                            help="expose the installed message at or after a public 2 ms receipt-relative gate")
        parser.add_argument("--reference-checkpoint", type=Path, help="immutable model path or inherited /proc/self/fd/N; selects strict mode")
        if cmd == "observe":
            parser.add_argument("--upstream-relay-host", metavar="HOST",
                                help="connect the observer to HOST at the positional relay port")
            parser.add_argument("--addressed-exit-sha256", help=argparse.SUPPRESS)
            parser.add_argument("--reference-checkpoint-socket", type=Path, help=argparse.SUPPRESS)
        parser.add_argument("--immutable-direct-checkpoint", action="store_true",
                            help="require an immutable model descriptor for direct gated cover preparation")
        parser.add_argument("--receipt-gated-output", action="store_true",
                            help="wait for qualified visible readiness before completing staged output in both dispatcher roles")
        parser.add_argument("--kernel-notification-wait", action="store_true",
                            help="use a blocking credentialed recvmsg in the gated direct joined profile")
        parser.add_argument("--direct-joined-handoff", action="store_true",
                            help="select the gated addressed slot and trace enrolled receiver writes")
        parser.add_argument("--sender-exit-read-set", action="store_true",
                            help="use a single Linux read set for the authenticated dispatcher exit wait")
        parser.add_argument("--measure-publication", action="store_true",
                            help="bracket receipt publication for offline replay")
        parser.add_argument("--hold-receipt",action="store_true")
        parser.add_argument("--watch-commit",action="store_true")
        inputs = parser.add_mutually_exclusive_group()
        inputs.add_argument("--private-prompt",type=Path)
        inputs.add_argument("--private-record",type=Path,help="one fixed 65-byte private file for the uniform decode cover")
        parser.add_argument("--addressed-reference",type=Path)
        parser.add_argument("--owner-admission-helper", type=Path, help="use the enrolled fixed-work cover admission helper")
        parser.add_argument("--addressed-exit-helper", type=Path, help="use the enrolled direct-write sidecar for addressed output")
        parser.add_argument("--private-read-chunks", action="store_true")
        parser.add_argument("--count-before-wait", action="store_true",
                            help="capture chunked reads with a pipe byte count before each poll")
        parser.add_argument("--checkpoint-queue", action="store_true")
        mode.add_argument("--checkpoint-seconds",type=int)
        mode.add_argument("--checkpoint", choices=("ready","miss"))
        mode.add_argument("--read-before-eof", action="store_true")
        mode.add_argument("--consume-recipient", action="store_true")
        mode.add_argument("--stage-public-eof", action="store_true")
        mode.add_argument("--public-eof-jitter", dest="public_jitter", action="store_true")
        mode.add_argument("--probe-clock", action="store_true")
        mode.add_argument("--probe-wakes", action="store_true")
        mode.add_argument("--stage-jitter", action="store_true")
        mode.add_argument("--stage-output", action="store_true")
        mode.add_argument("--hold-writer", action="store_true")
        if cmd == "launch":
            parser.add_argument("--campaign", type=Path, help="reserve a private audit slot before candidate preflight")
            parser.add_argument("--observe-enclave-departure", action="store_true",
                                help="observe the public-lifetime enclave inventory before host cleanup")
            parser.add_argument("--candidate-relay", type=Path, help="path to the pinned x86 relay for a candidate capture")
            parser.add_argument("--public-grant",choices=("grant","stop"))
            parser.add_argument("--grant-delay-ms",type=int,default=0)
            parser.add_argument("--scheduled-retirement",action="store_true")
            parser.add_argument("--eof-retirement",action="store_true")
            parser.add_argument("--require-disjoint-domains",action="store_true")
            parser.add_argument("--standby-worker",type=Path)
            parser.add_argument("--trace-public-wakes",action="store_true")
            cuts = parser.add_mutually_exclusive_group()
            cuts.add_argument("--cut-receipt",action="store_true")
            cuts.add_argument("--response-half-close",action="store_true")
        for name in names:
            parser.add_argument(name, type=int if name == "port" else Path)
    args = vars(cli.parse_args())
    action = args.pop("action")
    (launch if action == "launch" else observe)(**args)
