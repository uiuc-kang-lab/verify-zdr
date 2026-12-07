"""Replay completed canonical candidate launches with one enrolled two-role client.

Run canonical_candidate_replay.py IMAGE VERIFIER CLIENT ENCODER GENUINE_RUN COVER_RUN.
Use --single-role ROLE and one run directory to replay an individual attempt.
Use separate output directories and retain the original task traces. Both
captures use the fixed candidate enclave name. --fixture-case selects the genuine
input. A private cover capture also needs --private-prompt and --reference-binary.
The signed service identity and trusted supervisor's client enrollment are separate
evidence. The comparison fixes the recorded launch and instrumentation settings.
Fresh epoch identifiers, paths and privileged supervisor role metadata are outside
that comparison. This command checks individual executions, without inferring timing equality.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path
import sys
import tempfile

from addressed_reference import check as check_addressed, digest, private_input
from addressed_reference import framed_gate
from canonical_candidate_profile import ALLOCATION_FREE_WITHHELD_RECIPIENT, COMMON_REFUSAL_RECIPIENT, FRAMED_PROFILES, JOINED_FRAMED_PROFILES, POSTFORK_PROFILES, DIRECT_FRAME_PROFILES, CLIENT, ENCODER, IMAGE, PROFILE, UNIFORM_PUBLICATION_RECIPIENT, UNIFORM_QUALIFICATION_RECIPIENT, UNIFORM_UNPACK_RECIPIENT, UNIFORM_EXCHANGE_PROFILES, UNIFORM_DECODE_PROFILES, PRIVATE_NOTIFICATION_PROFILES, SUPERVISED_IMAGES, FIXED_ROUND_PROFILES, MEASURED_IMAGES, candidate, public_lifetime_seconds, supervised_evidence
from check_canonical_client_roles import check as check_selector
from check_dispatcher_epochs import check_epoch
from checkpoint_observer import DISPATCH_DELAY_NS
from compare_response_decoder import Image
from development_profiles import FIXTURE_CASES, SEPARATE_DEADLINES_POLICY as POLICY
from direct_joined_trace import check as check_direct, check_available_sources
from dispatcher_reads import check as check_reads
from relay_extent import module_tools
from replay_session import VERIFIER, checkpoint_result, packets, read_frames
from replay_shared_writer_launch import load, measured_image, session_view
from staged_dispatch import check as check_staged
from ticket_endpoint import check as check_endpoint, check_stream
from writer_retirement import check as check_retirement


def enrollment(row, role, report, checkpoint, profile=None):
    pins = candidate(profile)
    expected = dict(profile=pins.name, role=role, client_sha256=pins.client,
                    encoder_sha256=pins.encoder, policy_sha256=pins.policy,
                    stdin_kind='socket' if role == 'cover' else 'pipe')
    fields = set(expected) | {'pid','process_inode','stdin_inode'}
    if 'stdin_writer_fd' in row:
        if (role != 'genuine' or pins.name not in UNIFORM_DECODE_PROFILES
                or type(row['stdin_writer_fd']) is not int or row['stdin_writer_fd'] <= 2):
            raise ValueError("unexpected enrolled prompt pipe writer")
        fields.add('stdin_writer_fd')
    if (role not in ('genuine','cover') or set(row) != fields
            or any(row[k] != v for k,v in expected.items())
            or any(type(row[k]) is not int or row[k] <= 0 for k in ('pid','process_inode','stdin_inode'))
            or report['client_sha256'] != pins.client or report['policy_sha256'] != pins.policy
            or row['pid'] != report['checkpoint_client_pid'] or row['pid'] != checkpoint['sender_pid']
            or row['process_inode'] != checkpoint['enrolled_inode'] or row['process_inode'] != checkpoint['sender_inode']):
        raise ValueError('different live candidate role, executable, stdin or receipt sender')


def owner(row, enrolled, ticket, stream, endpoint, checkpoint, profile=None, *, refused=False, fixed_prompt_file=False):
    keys = {'profile','pid','process_inode','prompt_query_ns','prompt_decision_ns','prompt_accepted',
            'request_cue_ns','ticket_observed_ns','eof_ns','owner_tid','port_fd'}
    if "presealed_reference_fd" in row:
        fd = row["presealed_reference_fd"]
        if profile not in UNIFORM_DECODE_PROFILES or type(fd) is not int or fd <= 2 or fd == row["port_fd"]:
            raise ValueError("invalid presealed owner executable descriptor")
        keys.add("presealed_reference_fd")
    if "prompt_reply_start_ns" in row:
        if (profile not in UNIFORM_DECODE_PROFILES or type(row["prompt_reply_start_ns"]) is not int
                or not row["prompt_query_ns"]<=row["prompt_reply_start_ns"]<=row["prompt_decision_ns"]):
            raise ValueError("invalid owner admission send clock")
        keys.add("prompt_reply_start_ns")
    if "reply_buffer" in row:
        if row["reply_buffer"] != "shared-byte-v1":
            raise ValueError("unknown owner reply buffer")
        keys.add("reply_buffer")
    if "admission_helper_sha256" in row:
        from candidate_owner_handoff import ADMISSION_SHA256
        fd = row.get("admission_fd")
        if (profile not in UNIFORM_DECODE_PROFILES or "presealed_reference_fd" not in row
                or type(fd) is not int or fd <= 2 or fd in (row["presealed_reference_fd"], row["port_fd"])
                or row["admission_helper_sha256"] != ADMISSION_SHA256 or "encoder_read_buffer" in row
                or "input_encoder_sha256" in row or row.get("input_record_bytes") != 65):
            raise ValueError("different owner admission helper enrollment")
        keys.update(("admission_fd", "input_record_bytes"))
        row = {k:v for k,v in row.items() if k != "admission_helper_sha256"}
    if "encoder_read_buffer" in row:
        if profile not in UNIFORM_DECODE_PROFILES or row["encoder_read_buffer"] != "fixed-1053-v1":
            raise ValueError("unknown owner encoder read buffer")
        row = {k:v for k,v in row.items() if k != "encoder_read_buffer"}
    if fixed_prompt_file:
        if profile not in UNIFORM_DECODE_PROFILES or row.get("input_format") != "fixed-record-v1":
            raise ValueError("expected fixed private owner input format")
        row = {key:value for key,value in row.items() if key != "input_format"}
    if profile in UNIFORM_DECODE_PROFILES and "admission_fd" not in keys:
        pin = supervised_evidence(profile)["reference"]["sha256"]
        if row.get("input_encoder_sha256") != pin or row.get("input_record_bytes") != 65:
            raise ValueError("different private owner encoder or record width")
        row = {k:v for k,v in row.items() if k not in ("input_encoder_sha256","input_record_bytes")}
    if (set(row) != keys or row['profile'] != candidate(profile).name or row['profile'] != enrolled['profile']
            or row['prompt_accepted'] is not (not refused)
            or (refused and (profile not in UNIFORM_EXCHANGE_PROFILES or row['request_cue_ns'] is None
                             or ticket.get('local_receipt') != 0 or checkpoint['bit'] != 0))
            or any(type(row[k]) is not int for k in keys - {'profile','prompt_accepted','request_cue_ns','reply_buffer'})
            or row['owner_tid'] <= 0 or row['port_fd'] <= 2
            or (row['pid'],row['process_inode']) != (enrolled['pid'],enrolled['process_inode'])
            or set(ticket) != {'client_pid','local_receipt','sampled_ns','supplied_ns','bit'}
            or any(type(x) is not int for x in ticket.values()) or ticket['local_receipt'] not in (0,1)
            or ticket['client_pid'] != row['pid'] or ticket['bit'] != checkpoint['bit']):
        raise ValueError('different candidate owner or ticket')
    bound = check_endpoint(endpoint, row['pid'], row['process_inode'])
    if bound['inherited_stream_inode'] != enrolled['stdin_inode']:
        raise ValueError('candidate owner stream differs from enrolled stdin')
    check_stream(stream,ticket,checkpoint,dict(target_ns=checkpoint['deadline_ns']+DISPATCH_DELAY_NS))
    query, decision, cue, observed, eof = (row[k] for k in
        ('prompt_query_ns','prompt_decision_ns','request_cue_ns','ticket_observed_ns','eof_ns'))
    if (observed != stream['observed_ns'] or eof != stream['eof_ns']
            or not checkpoint['start_ns'] <= query <= decision <= observed <= eof
            or (cue is not None and (type(cue) is not int or not decision <= cue <= eof))
            or (ticket['local_receipt'] == 1 and (cue is None or cue > observed))):
        raise ValueError('candidate prompt admission, request cue and cutoff ticket out of order')


def cover_preload(parent, client_pid, port, owner_birth, reference_fd=None):
    """The parent supplies the cover record before the owner starts answering queries."""
    starts = [i for i,r in enumerate(parent[:owner_birth]) if "CLONE_THREAD" not in r and
              re.fullmatch(rf"clone(?:3)?\(.*\)\s+= {client_pid}",r)]
    if len(starts)!=1:
        raise ValueError("missing client birth before cover preload")
    if reference_fd is not None:
        seals = "F_SEAL_SEAL|F_SEAL_SHRINK|F_SEAL_GROW|F_SEAL_WRITE"
        sealed = [i for i,r in enumerate(parent[:starts[0]])
                  if re.fullmatch(rf"fcntl\({reference_fd}, F_ADD_SEALS, {re.escape(seals)}\)\s+= 0", r)]
        if not sealed or any(r.startswith(f"close({reference_fd})") for r in parent[sealed[-1]+1:owner_birth]):
            raise ValueError("owner executable was not retained from before client launch")
    sent = 0
    base = None
    for row in parent[starts[0]+1:owner_birth]:
        if row.startswith(f"close({port})"):
            raise ValueError("cover input port closed before owner handoff")
        if not re.match(rf"(?:sendto|sendmsg|sendmmsg|write|writev)\({port:#x},",row):
            continue
        call = re.fullmatch(rf"sendto\({port:#x}, (0x[0-9a-f]+), (0x[0-9a-f]+), 0, 0, 0\)\s+= (0x[0-9a-f]+)",row)
        if not call:
            raise ValueError("incomplete cover preload send")
        address, demand, count = (int(v,16) for v in call.groups())
        if base is None:
            base = address
        if address!=base+sent or demand!=65-sent or not 0<count<=demand:
            raise ValueError("different cover preload send cursor")
        sent += count
    if sent!=65:
        raise ValueError("missing fixed cover client preload")


def check_owner_replies(worker, port, reads):
    # Both the prompt decision and the ticket reply are sent by this thread on
    # the inherited owner socket. Trace pointers can certify reuse within a run.
    query = worker.index(reads[0])
    next_request = worker.index(reads[1], query + 1)
    ticket = worker.index(reads[-1], next_request)
    writes = re.compile(rf"(?:write|writev|sendto|sendmsg|sendmmsg)\({port:#x},")
    send = re.compile(rf"sendto\({port:#x}, (0x[0-9a-f]+), 0x1, 0, 0, 0\)\s+= (0x1|-1 EINTR\b.*|\? ERESTARTSYS\b.*)")
    address = None
    complete = [False, False]
    for i, row in enumerate(worker):
        if re.match(rf"close\({port}\)", row):
            raise ValueError("owner reply socket closed in ticket worker")
        if not writes.match(row):
            continue
        stage = 0 if query < i < next_request else 1
        if (stage == 1 and i <= ticket) or complete[stage]:
            raise ValueError("unexpected owner reply order")
        call = send.fullmatch(row)
        if call is None or int(call[1],16) == 0 or (address is not None and call[1] != address):
            raise ValueError("different owner reply buffer or transfer")
        address = call[1]
        complete[stage] = call[2] == "0x1"
    if complete != [True, True]:
        raise ValueError("incomplete owner replies")


def owner_receives(run, row, reader, local):
    """Re-read the stream credential records from both supervisor tasks."""
    from dispatcher_trace import CLONE
    from sender_exit_trace import credentialed_receive
    port, tid, pid = row['port_fd'], row['owner_tid'], row['pid']
    if len({tid,reader['pid'],reader['tid'],pid}) != 4 or reader['fd'] == port:
        raise ValueError('ambiguous candidate supervisor task or socket')
    parent = (run/f"checkpoint.timer.{reader['pid']}").read_text().splitlines()
    birth, = [i for i,line in enumerate(parent) if (m := CLONE.fullmatch(line)) and int(m[1]) == tid]
    if row.get("profile") in UNIFORM_DECODE_PROFILES and ("presealed_reference_fd" in row or any(r.startswith("pipe2(") for r in parent)):
        cover_preload(parent,pid,port,birth,row.get("presealed_reference_fd"))
        if "admission_fd" in row:
            cover_preload(parent,pid,port,birth,row["admission_fd"])
    worker = (run/f'checkpoint.timer.{tid}').read_text().splitlines()
    if not worker or not re.fullmatch(r'exit\(0\)\s+= \?',worker[-1]):
        raise ValueError('incomplete candidate owner thread')
    raw_stream = re.compile(rf'(?:recvmsg\({port},|recvfrom\({port:#x},)')
    def received(lines):
        return [line for line in lines if raw_stream.match(line)]
    def packet(line, data, capacity):
        m = credentialed_receive(re.escape(data),capacity).fullmatch(line)
        if not m or int(m[1]) != port or int(m[2]) != pid or int(m[3]) == port:
            raise ValueError('different credentialed candidate owner packet or sender')
    reads = received(worker)
    tail = received(parent[birth+1:])
    cue = row['request_cue_ns']
    # With equal timestamp samples use the task ordering from the raw stream.
    early = len(reads) == 3
    if early:
        if cue is None or cue > row['ticket_observed_ns']:
            raise ValueError('early owner cue disagrees with sampling')
        packet(reads[1],'A',1)
    elif len(reads) != 2 or local or (cue is not None and cue < row['ticket_observed_ns']):
        raise ValueError('invalid candidate owner order')
    packet(reads[0],'P',1)
    packet(reads[-1],rf'\{local}',2 if early else 1)
    if row.get('reply_buffer') == 'shared-byte-v1':
        check_owner_replies(worker,port,reads)
    if not early and cue is not None:
        if not tail:
            raise ValueError('missing late owner cue')
        packet(tail.pop(0),'A',1)
    if len(tail) != 1:
        raise ValueError('missing or repeated candidate owner EOF')
    if early or cue is not None:
        eof = rf'recvfrom\({port:#x}, 0x[0-9a-f]+, 0x1, 0, 0, 0\)\s+= 0'
    else:
        eof = rf'recvmsg\({port}, .*msg_iov=\[\{{iov_base="", iov_len=1\}}\], msg_iovlen=1, .*\}}, MSG_CMSG_CLOEXEC\)\s+= 0'
    if not re.fullmatch(eof,tail[0]):
        raise ValueError('different candidate owner stream termination')


def genuine_worker(rows):
    """The genuine tracer records both send cursors and omits recvfrom."""
    fd = None
    cursor = iter(rows)
    for width in (1085,36):
        remaining = width
        while remaining:
            row = next(cursor,'')
            call = re.fullmatch(r'sendto\((0x[0-9a-f]+), 0x[0-9a-f]+, (0x[0-9a-f]+), 0x4000, 0, 0\)\s+= (0x[0-9a-f]+)',row)
            if not call:
                raise ValueError('missing genuine candidate worker send')
            sock, requested, written = (int(value,16) for value in call.groups())
            if sock <= 2 or (fd is not None and fd != sock) or requested != remaining or not 0 < written <= remaining:
                raise ValueError('different genuine candidate socket or send cursor')
            fd = sock
            remaining -= written
    if (not re.fullmatch(rf'close\({fd}\)\s+= 0',next(cursor,'')) or
            not re.fullmatch(r'exit\(0\)\s+= \?',next(cursor,'')) or list(cursor)):
        raise ValueError('incomplete genuine candidate transport cleanup')


def launch_settings(run, signed_instance):
    from canonical_candidate_profile import ENCLAVE_NAME
    launch = run['launch']
    cpu_ids = launch['CPUIDs']
    counts = ('requested_mib','vcpus','allocated_small_hugepages','initial_small_hugepages','final_small_hugepages')
    if (any(type(run[k]) is not int or run[k] < 0 for k in counts)
            or run['vcpus'] != 2 or run['requested_mib'] != 4620
            or run['allocated_small_hugepages'] - run['initial_small_hugepages'] != 262
            or run['initial_small_hugepages'] != run['final_small_hugepages']
            or type(launch['NumberOfCPUs']) is not int or launch['NumberOfCPUs'] != run['vcpus']
            or type(launch['MemoryMiB']) is not int or launch['MemoryMiB'] != run['requested_mib']
            or not isinstance(cpu_ids,list) or len(cpu_ids) != run['vcpus']
            or any(type(cpu) is not int or cpu < 0 for cpu in cpu_ids) or len(set(cpu_ids)) != len(cpu_ids)
            or launch['EnclaveName'] != ENCLAVE_NAME
            or 'forwarded_receipt_bytes' in run):
        raise ValueError('different candidate launch allocation or interrupted profile')
    # These CPU IDs are assigned to the enclave and reported by the public
    # launch. This makes no claim about host thread scheduling or affinity.
    return (signed_instance,launch['EnclaveName'],tuple(sorted(cpu_ids)),run['initial_small_hugepages'])


def preloaded_reads(rows, cover, *, traced_owner_dup=False):
    """Check the accepted fixed record on the input descriptor before release."""
    rows = [row for row in rows if not row.startswith("--- SIG")]
    close = re.fullmatch(r'close\((\d+)\)\s+= 0', rows[-1]) if rows else None
    if not close or int(close[1]) <= 2:
        raise ValueError("missing preloaded input close")
    fd = int(close[1])
    interrupted = (r"(?:-1 EINTR \(Interrupted system call\)|(?:\?|-1) ERESTARTSYS "
                   r"\((?:To be restarted if SA_RESTART is set|Unknown error 512)\))")
    end = len(rows)-1
    if cover:
        # Walk back from close through the decision read and prompt cue. A
        # signal can interrupt either syscall before it transfers its byte.
        for operation in ("read", "write"):
            call = rf"{operation}\({fd:#x}, (0x[0-9a-f]+), 0x1\)\s+= "
            done = re.fullmatch(call+"0x1",rows[end-1]) if end else None
            if done is None:
                raise ValueError("incomplete pre-release owner admission exchange")
            end -= 1
            while end and (retry := re.fullmatch(call+interrupted,rows[end-1])):
                if retry[1] != done[1]:
                    raise ValueError("different owner exchange retry address")
                end -= 1
        done_writes = sum(bool(re.fullmatch(r"write\(0x[0-9a-f]+, 0x[0-9a-f]+, 0x1\)\s+= 0x1",row))
                          for row in rows)
        if done_writes != 1:
            raise ValueError("unexpected prompt cue count")
    read = re.compile(rf'read\({fd:#x}, (0x[0-9a-f]+), (0x[0-9a-f]+)\)\s+= (0x[0-9a-f]+|{interrupted})')
    count = 0
    start = None
    # Locate the contiguous record reads ending just before the owner exchange
    # or close. Older operations may have reused the same descriptor number.
    begin = end
    while begin and read.fullmatch(rows[begin-1]):
        begin -= 1
    if traced_owner_dup:
        from cover_transport import owner_port_duplicate
        if not begin or owner_port_duplicate(rows[begin-1]) != fd:
            raise ValueError("preloaded input used a different owner socket")
    for row in rows[begin:end]:
        address, demand, result = read.fullmatch(row).groups()
        if start is None:
            start = int(address,16)
        if count==65 or int(address,16) != start+count or int(demand,16) != 65-count:
            raise ValueError("different preloaded input cursor")
        if result.startswith("0x"):
            progress = int(result,16)
            if not 0 < progress <= 65-count:
                raise ValueError("incomplete preloaded read")
            count += progress
    if count != 65:
        raise ValueError("missing complete preloaded prompt")


def check_prompt_writer(parent, client_pid, fd):
    """Follow the parent's enrolled pipe writer from creation through close."""
    from prearmed_trace import CLOSE
    births = [i for i,r in enumerate(parent) if re.fullmatch(rf"(?:clone3?|fork|vfork)\(.*\)\s+= {client_pid}",r)
              and "CLONE_THREAD" not in r]
    if len(births) != 1:
        raise ValueError("missing genuine client creation")
    birth, = births
    pipes = [(i,m) for i,r in enumerate(parent[:birth]) if
             (m := re.fullmatch(rf"pipe2\(\[(\d+), {fd}\], O_CLOEXEC\)\s+= 0", r))]
    if not pipes:
        raise ValueError("missing enrolled prompt pipe")
    created, pair = pipes[-1]
    read_fd = int(pair[1])
    if min(read_fd,fd) <= 2 or read_fd == fd:
        raise ValueError("invalid prompt pipe descriptors")
    closed = next((i for i in range(created+1,len(parent))
                   if (m := CLOSE.fullmatch(parent[i])) and int(m[1])==fd),None)
    if closed is None or closed<=birth:
        raise ValueError("invalid prompt writer lifetime")
    writes = [(i,r) for i,r in enumerate(parent[created+1:closed],created+1)
              if re.match(rf"(?:write|writev|sendto|sendmsg|sendmmsg)\({fd:#x},",r)]
    release = next((i for i in range(created+1,closed)
                    if (m := CLOSE.fullmatch(parent[i])) and int(m[1])==read_fd),None)
    if (len(writes)!=1 or release is None or not birth < release < writes[0][0]
            or not re.fullmatch(rf"write\({fd:#x}, 0x[0-9a-f]+, 0x41\)\s+= 0x41",writes[0][1])):
        raise ValueError("expected one complete 65-byte client prompt write")


def request_release_timing(trace, origin, target, *, timer_seen=None, samples=None, owner_before_send=None, owner_reply=None, decision_read=None):
    """Place the client's absolute request target on the checked relay clock."""
    from commit_observer import send_indices
    last_second = send_indices(trace,"second")[1]
    last_request = send_indices(trace,"request")[1]
    calls = trace["observer_monotonic_brackets_ns"]
    second_start,second_end = calls[last_second]
    first_header_end = calls[last_second+1][1]
    request_end = calls[last_request][1]
    # Authentication can finish while the final handshake send is in progress.
    # The compiled client adds one second to its post-authentication sample.
    sample = target-1_000_000_000
    if sample < origin+second_start or target > origin+first_header_end:
        raise ValueError("request release conflicts with authenticated handshake or first request read")
    header = origin+first_header_end
    result = dict(second_send_sample_to_target_ns=target-(origin+second_end),
                  target_to_first_header_sample_ns=header-target,
                  target_to_request_send_sample_ns=origin+request_end-target)
    if timer_seen is not None:
        if timer_seen < target:
            raise ValueError("checkpoint timer wait predates request release")
        # Entry to the checkpoint timer wait follows the successful sleep.
        # Trace samples give upper bounds; the tracer may report a syscall late.
        entry_upper = return_upper = min(timer_seen,header)
        if samples is not None:
            entry_upper = min(entry_upper,samples["entry"])
            return_upper = min(return_upper,samples["return"])
            result["release_trace_samples_relative_to_target_ns"] = {
                k:v-target for k,v in samples.items()}
        entry_lower = sample
        if owner_before_send is not None:
            # The cover must consume this owner's decision before entering
            # the native sleep. The post-send sample cannot give this bound.
            entry_lower = max(entry_lower,owner_before_send)
            result["owner_before_send_relative_to_target_ns"] = owner_before_send-target
        if owner_reply is not None:
            query, after_send = owner_reply
            before_send = query if owner_before_send is None else owner_before_send
            if not sample <= query <= before_send <= after_send:
                raise ValueError("owner reply conflicts with post-authentication clock")
            entry_lower = max(entry_lower, before_send)
        if entry_lower > entry_upper:
            raise ValueError("owner decision conflicts with client request sleep observation")
        earliest_eligible = max(target,entry_lower)
        result["preparation_overrun_ns"] = [earliest_eligible-target,max(0,entry_upper-target)]
        if owner_reply is not None:
            # The decision becomes available during send, and necessarily
            # before the client's sleep. The client encodes its preload in parallel.
            available_low = max(target, before_send)
            available_high = max(target, min(after_send, entry_upper))
            result["owner_reply"] = dict(
                query_to_send_return_sample_ns=after_send-query,
                send_return_sample_relative_to_target_ns=after_send-target,
                availability_overrun_ns=[available_low-target, available_high-target],
                remaining_preparation_overrun_ns=[0, max(target,entry_upper)-available_low])
            if decision_read is not None:
                # First read attempt and eventual success may span EINTRs.
                # Receipt cannot precede availability, or precede read entry.
                first_cap = min(entry_upper,decision_read["entry"])
                last_cap = min(entry_upper,decision_read["return"])
                if last_cap<before_send or first_cap<sample:
                    raise ValueError("owner send conflicts with client decision read")
                result["owner_reply"]["decision_unavailable_after_read_entry_ns"] = [
                    max(0,before_send-first_cap),min(after_send,last_cap)-sample]
                result["owner_reply"]["ready_to_read_completion_ns"] = [0,last_cap-before_send]
                result["owner_reply"]["read_entry_to_completion_ns"] = [
                    max(0,before_send-first_cap),last_cap-sample]
                result["owner_reply"]["read_samples_relative_to_target_ns"] = {
                    k:v-target for k,v in decision_read.items()}
        result["eligible_to_sleep_return_ns"] = [0,return_upper-earliest_eligible]
        result["sleep_return_to_header_sample_ns"] = [header-return_upper,header-earliest_eligible]
    return result


def dispatcher(run, folder, role, summary, cue, profile=None, *, traced_owner_dup=False):
    """Recreate sanitized projections from the launch's per-task syscall files."""
    from cover_transport import archive_worker
    from dispatcher_trace import archive as archive_dispatcher, check as check_dispatcher
    from prearmed_trace import archive
    from replay_wake_order import restarted_stamp, stamp
    pid = summary['checkpoint_client_pid']
    original = run/f'checkpoint.timer.{pid}'
    if role == 'cover' or profile in FIXED_ROUND_PROFILES:
        raw = original.read_text().splitlines()
        release, = [i for i,row in enumerate(raw) if stamp(row) is not None]
        first = release
        # Input close precedes the first attempt. A signal can interrupt the
        # sleep, in which case the native helper reuses the absolute target.
        while first and (raw[first-1].startswith("--- ") or restarted_stamp(raw[first-1])==stamp(raw[release])):
            first -= 1
        before = raw[:first]
        if profile in FIXED_ROUND_PROFILES:
            preloaded_reads(before, role == "cover", traced_owner_dup=traced_owner_dup)
    if role == "cover" and profile not in FIXED_ROUND_PROFILES:
        # P's one-byte write, admission read and drop precede the absolute
        # release. Only fixed syscall metadata is compared, never the buffer.
        write = re.compile(r'write\((0x[0-9a-f]+), 0x[0-9a-f]+, 0x1\)\s+= 0x1')
        admission, = [(i,int(m[1],16)) for i,line in enumerate(before) if (m := write.fullmatch(line))]
        i, port = admission
        read = rf'read\({port:#x}, 0x[0-9a-f]+, 0x1\)\s+= 0x1'
        if (port <= 2 or not re.fullmatch(read,before[i+1])
                or not re.fullmatch(rf'close\({port}\)\s+= 0',before[i+2])):
            raise ValueError('different pre-release owner admission exchange')
    with tempfile.TemporaryDirectory() as scratch:
        projection = Path(scratch)
        archive(original,projection)
        # archive_dispatcher expects raw traces in the parent of session/.
        from dispatcher_trace import children
        child_ids = children(original.read_text().splitlines())
        if len(child_ids) != 2 or len(set([pid,*child_ids])) != 3:
            raise ValueError('different candidate worker/dispatcher enrollment')
        target = projection/'session'
        target.mkdir()
        for tid in [pid,*child_ids]:
            name = f'checkpoint.timer.{tid}'
            (projection/name).symlink_to((run/name).resolve(strict=True))
        worker = archive_dispatcher(target,pid)
        from canonical_candidate_profile import FIXED_READER_RECIPIENT
        traced_masks=profile==FIXED_READER_RECIPIENT
        if role == 'cover':
            archive_worker(projection,target,pid,worker,traced_masks=traced_masks)
        else:
            from cover_transport import worker_body
            raw_worker=(run/f'checkpoint.timer.{worker}').read_text().splitlines()
            genuine_worker(worker_body(raw_worker) if traced_masks else raw_worker)
        (projection/'prearmed.trace').rename(target/'prearmed.trace')
        if any(file.read_bytes() != (folder/file.name).read_bytes() for file in target.iterdir()):
            raise ValueError('candidate dispatcher projections differ from raw task traces')
    return check_dispatcher(folder,summary,candidate_role=role,candidate_cue=cue,candidate_profile=profile,traced_owner_dup=traced_owner_dup)


def private_notification_binding(binding, receiver):
    def identity(value):
        return (type(value) is list and len(value) == 2
                and all(type(n) is int for n in value) and value[0] >= 0 and value[1] > 0)

    if (not isinstance(binding, dict) or set(binding) != {"directory", "node", "receiver", "uid", "directory_mode"}
            or type(binding["directory_mode"]) is not int or binding["directory_mode"] != 0o700
            or type(binding["uid"]) is not int or binding["uid"] < 0
            or not all(identity(binding[k]) for k in ("directory", "node", "receiver"))
            or binding["directory"][0] != binding["node"][0] or binding["directory"] == binding["node"]
            or binding["receiver"] != receiver):
        raise ValueError("different private notification directory or receiver")


def check_arm(run_path, folder, summary, role, fixture, measured, verifier, work, tools,
              private_prompt, reference_binary, reference_checkpoint, profile=None, addressed_exit_helper=None, fixed_prompt_file=False, compare_pipe_windows=False, require_genuine_writer_cost=False):
    if "upstream_observer" in summary:
        raise ValueError("single-host replay cannot assign remote relay events to the local clock")
    pins = candidate(profile)
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'tee/release'))
    from observer_tcp_returns import replay as replay_tcp
    cover = role == 'cover'
    event = checkpoint_result(summary, addressed=cover, dispatcher_clients=(pins.client,))
    row = load(folder/'candidate-enrollment.json')
    enrollment(row,role,summary,event,profile)
    receipt = event['bit']
    framed = pins.name in FRAMED_PROFILES and not cover
    refused = fixture == 'refused65'
    if refused and (pins.name not in UNIFORM_EXCHANGE_PROFILES or receipt != 0):
        raise ValueError('refused input produced readiness or selected a different exchange')
    model_prompt, model_answer = FIXTURE_CASES[fixture]
    prompt = 'hello' if cover else model_prompt
    answer = '' if cover or not receipt else model_answer
    run = load(folder/'result.json')
    if (run['relay_exit'] != 0 or summary['receipt_matches_observed_response'] is not True
            or summary.get('checkpoint_clock_origin_ns', summary.get('request_trace_origin_ns')) is None
            or type(summary.get('checkpoint_seconds')) is not int
            or (run['prompt'],run['answer'],run['token_limit']) != (prompt,answer,2)
            or (summary['prompt'],summary['answer'],summary['token_limit']) != (prompt,answer,2)
            or type(summary['client_exit']) is not int or summary['client_exit'] != (0 if framed or pins.name in JOINED_FRAMED_PROFILES else int(not receipt))
            or run['initial_small_hugepages'] != run['final_small_hugepages']):
        raise ValueError('different candidate fixture, completion or cleanup')
    module = check_epoch(folder, summary, measured, verifier, work, tools, profiles=((pins.image,pins.client,pins.policy),), policy_pin=pins.policy)
    frames = read_frames((folder/'public-frames.bin').read_bytes())
    if refused and tuple(len(frames[k]) for k in ("request", "response", "receipt")) != (1081, 46, 32):
        raise ValueError("incomplete framed refusal exchange")
    if summary['observed_payload_bytes'] != {k:len(v) for k,v in frames.items()}:
        raise ValueError('frame lengths differ from candidate observation')
    public_setup = launch_settings(run,tools[1](module,True)[0])
    if (summary.get('stage') != 'forward_receipt' or summary.get('ownership_checks') != ['offer','second','response']
            or 'publication_poll_ns' not in event or 'publication_signal_ns' in event
            or (folder/'public-grant.json').exists() or (folder/'scheduled-retirement.json').exists()):
        raise ValueError('different candidate relay or publication profile')
    trace = replay_tcp(load(folder/'socket-returns.json'),packets(frames))
    from checkpoint_observer import request_brackets
    sent,response_read,eof = request_brackets(summary,trace)
    if not cover:
        wake = summary['request_wake']
        if (set(wake) != {'request_forwarded_ns','startup_wake_ns'} or any(type(t) is not int for t in wake.values())
                or not sent <= wake['request_forwarded_ns'] <= response_read
                or not wake['request_forwarded_ns'] <= wake['startup_wake_ns'] <= eof):
            raise ValueError('different candidate request wake')
    reader = load(folder/'notification-reader.json')
    endpoint = load(folder/'notification-endpoint.json')
    if (set(endpoint) != {'pid','process_inode','receiver'} or endpoint['pid'] != row['pid']
            or endpoint['process_inode'] != row['process_inode'] or not isinstance(endpoint['receiver'],list)
            or len(endpoint['receiver']) != 2 or any(type(x) is not int for x in endpoint['receiver'])
            or endpoint['receiver'][0] < 0 or endpoint['receiver'][1] <= 0
            or set(reader) != {'pid','tid','fd','process_inode','thread_inode'}
            or any(type(v) is not int or v <= 0 for v in reader.values())
            or reader['thread_inode'] == reader['process_inode']):
        raise ValueError('different candidate notification enrollment')
    namespace = folder/'notification-namespace.json'
    has_private_notification = namespace.exists()
    if has_private_notification:
        if pins.name not in PRIVATE_NOTIFICATION_PROFILES:
            raise ValueError("unexpected private notification profile")
        private_notification_binding(load(namespace), endpoint["receiver"])
    direct = load(folder/'direct-joined-trace.json')
    check_available_sources(direct,folder,reader)
    joined_trace = check_direct(direct,reader,event,addressed_publication=bool(cover and receipt),require_kernel_notification_wait=True)
    target = event['deadline_ns'] + DISPATCH_DELAY_NS
    for filename in ('candidate-owner.json','addressed-reference.json','ticket-endpoint.json','local-ticket.json','ticket-stream.json'):
        if (folder/filename).exists() != cover:
            raise ValueError('candidate role differs from owner or addressed evidence')
    owner_record = load(folder/'candidate-owner.json') if cover else None
    supervisor_trace = run_path / f"checkpoint.timer.{reader['pid']}"
    parent_rows = supervisor_trace.read_text().splitlines()
    traced_owner_dup = any(line.startswith("pipe2(") for line in parent_rows)
    if "stdin_writer_fd" in row:
        check_prompt_writer(parent_rows,row["pid"],row["stdin_writer_fd"])
    dispatch = dispatcher(run_path,folder,role,summary,cover and owner_record['request_cue_ns'] is not None,profile,
                          traced_owner_dup=traced_owner_dup)
    if cover:
        local = load(folder/'local-ticket.json')
        ticket_endpoint = load(folder/'ticket-endpoint.json')
        # A current common-refusal launcher frames raw input before starting
        # the host. Historical raw captures lack the fixed-file format field.
        if profile in (COMMON_REFUSAL_RECIPIENT, *FRAMED_PROFILES) and private_prompt is not None and owner_record.get("input_format") == "fixed-record-v1":
            fixed_prompt_file = True
        owner(owner_record,row,local,load(folder/'ticket-stream.json'),ticket_endpoint,event,profile,refused=refused,fixed_prompt_file=fixed_prompt_file)
        if ticket_endpoint['endpoints'][2] != endpoint['receiver']:
            raise ValueError('different notification socket in cover owner enrollment')
        admission_trace = None
        if fixed_prompt_file or "encoder_read_buffer" in owner_record or "admission_helper_sha256" in owner_record:
            from check_owner_encoder_trace import check as check_owner_encoder_trace
            admission_trace = check_owner_encoder_trace(run_path)
        else:
            owner_receives(run_path,owner_record,reader,local['local_receipt'])
        base = dict(checkpoint=event,receipt_sha256_of_response=frames['receipt'].hex(),
                    cover_client_stdout=summary['answer'],prearmed=dispatch)
        from contextlib import nullcontext
        from canonical_candidate_profile import fixed_round_checkpoint
        source = (fixed_round_checkpoint() if pins.name in FIXED_ROUND_PROFILES and reference_checkpoint is None
                  else nullcontext(reference_checkpoint))
        with source as model:
            reference = check_addressed(folder,base,summary,private_prompt,reference_binary,trace,model,
                                        candidate_cover=True,candidate_profile=profile,addressed_exit_helper=addressed_exit_helper,capture=run_path)
        if pins.name in FIXED_ROUND_PROFILES and reference.get("reference_images",{}).get("checkpoint") != "immutable-fd":
            raise ValueError("fixed-round cover requires its immutable checkpoint")
        if (reference.get('joined_handoff') != event['joined_handoff'] or
                not reference.get('reader_after_forward') or not reference.get('reference_images')):
            raise ValueError('missing joined addressed reference, reader or sealed executable evidence')
        reads = reference['private_output_reads']
        source = reference.get('addressed_record_received_ns',event['observed_ns'])
        delivered = reference['decoded_private_answer']
    else:
        reads = check_reads(summary['private_output_reads'],answer.encode(),event['start_ns'],target)
        source = target if reads['cumulative_bytes'] else 0
        delivered = answer
    retirement = check_retirement(summary['writer_retirement'],event['deadline_ns'],reads)
    from native_closed_stage import completion_source, replay_events
    events = replay_events(summary["staged_publication"],pins.name,reads,run_path,reader["pid"])
    stage = check_staged(events,event['deadline_ns'],reads,max(source,retirement['acquired_ns']),
                         retirement=retirement,checkpoint=event,require_sender=framed and pins.name in JOINED_FRAMED_PROFILES)
    source_reads = {}
    if framed:
        from genuine_frame_decoder import check_trace
        source_reads["genuine_frame_decoder"] = check_trace(run_path, parent_rows, row["pid"],
            summary["genuine_frame_decoder"], stage["bytes"], receipt, direct=pins.name in DIRECT_FRAME_PROFILES, gate_pin=framed_gate(pins.name)[1])
    if require_genuine_writer_cost and not cover:
        from genuine_writer_cost import check as check_genuine_writer_cost
        sender = run_path/f"checkpoint.timer.{row['pid']}"
        if row["pid"] != event["sender_pid"] or pins.name != COMMON_REFUSAL_RECIPIENT:
            raise ValueError("genuine writer cost requires the enrolled common-refusal sender")
        source_reads["genuine_writer_cost"] = check_genuine_writer_cost(sender.read_text().splitlines(),
                                                                        receipt,len(delivered.encode()))
    if event.get("sender_exit_receipts") == "both":
        source_reads["sender_exit_read_set"] = joined_trace["sender_wait"]["read_set"]
    if cover and reference.get("common_sidecar_report"):
        source_reads["common_sidecar_report"] = True
        source_reads["reported_sidecar_exit"] = reference["reported_sidecar_exit"]
        if reference.get("prelaunched_sidecar"):
            source_reads["prelaunched_sidecar"] = True
        if "presealed_sidecar_fd" in reference:
            source_reads["presealed_sidecar_fd"] = reference["presealed_sidecar_fd"]
    if cover and "sidecar_slot_ns" in reference:
        source_reads["sidecar_slot_ns"] = reference["sidecar_slot_ns"]
    if cover and admission_trace and "admission_helper_sha256" in admission_trace:
        source_reads["owner_admission"] = admission_trace
        if pins.name in POSTFORK_PROFILES:
            from check_owner_helper_exit import check as check_helper_exit
            source_reads["owner_helper_exit"] = check_helper_exit(run_path,admission_trace)
    if cover and owner_record.get("reply_buffer") == "shared-byte-v1":
        source_reads["shared_owner_reply_buffer"] = True
    if "closed_source_tid" in stage:
        from staged_dispatch import check_closed_source_trace
        if pins.name not in UNIFORM_DECODE_PROFILES:
            raise ValueError("unexpected closed-pipe staging profile")
        check_closed_source_trace(run_path,reader["pid"],stage)
        if "native_stage_sha256" in stage:
            from check_native_closed_stage import check as check_stage_counts
            source_reads["native_stage_instructions"] = check_stage_counts()
        if "publication_timer_fd" in stage:
            from check_public_deadlines import check_details, enrolled_reader
            raw_report=load(folder/"addressed-reference.json") if cover else summary
            physical=enrolled_reader(pins.name,raw_report,delivered.encode(),stage,retirement)
            checked = check_details(run_path,reader["pid"],stage,retirement,reads["cumulative_bytes"],
                                    poll_masks=reads.get("poll_masks"),
                                    fixed_reader=physical,
                                    prelaunched_sender_pid=row["pid"] if pins.name in POSTFORK_PROFILES else None,
                                    prelaunched_decoder_pid=(reference["reported_sidecar_exit"][0]
                                        if source_reads.get("prelaunched_sidecar") else
                                        summary["genuine_frame_decoder"]["pid"] if framed else None))
            if "fixed_pipe_reader" in checked:
                source_reads["fixed_pipe_reader"]=checked["fixed_pipe_reader"]
            source_reads.update(completion_source(pins.name,checked))
            if "recipient_raw_poll_masks" in checked:
                source_reads["recipient_raw_poll_masks"] = checked["recipient_raw_poll_masks"]
            if checked.get("public_pipe_after_sender_fork"):
                source_reads["public_pipe_after_sender_fork"] = True
            if checked["duplicated_pipe_guard"]:
                source_reads["duplicated_pipe_guard"] = True
            source_reads["prearmed_output_deadlines"] = True
        if "receipt_timer_fd" in stage:
            from check_public_deadlines import check_receipt_timer
            check_receipt_timer(run_path, reader, stage, event["publication_delay_ns"])
            source_reads["receipt_visibility_timer"] = True
            if "combined_timer_floor_ns" in stage:
                source_reads["combined_publication_timer"] = stage["publication_timing"]
        source_reads["closed_source_reads"] = [stage["bytes"], 0]
        if source_reads.get("duplicated_pipe_guard"):
            if compare_pipe_windows and "recipient_raw_poll_masks" in source_reads:
                from pipe_probe_windows import observed_close, release_windows, writer_close_lag
                closes = observed_close(stage,retirement,reads,source_reads["recipient_raw_poll_masks"])
                if pins.name in POSTFORK_PROFILES:
                    source_reads["writer_close_lag"] = writer_close_lag(stage, retirement, closes)
                source_reads["pipe_release_windows"] = release_windows(stage,closes,event["observed_ns"])
                source_reads["receipt_after_cutoff_ns"] = event["observed_ns"] - event["deadline_ns"]
                source_reads["cutoff_pipe_windows"] = release_windows(stage,closes,event["deadline_ns"])
            from dispatcher_reads import pipe_return_delays
            from commit_observer import send_indices
            origin = summary.get("request_trace_origin_ns",event["start_ns"])
            from replay_wake_order import stamp
            request_target = stamp((folder/"prearmed.trace").read_text().splitlines()[0])
            timer_entry = load(folder/"timer-entry.json")
            samples = None
            if "request_release_samples" in timer_entry:
                from dispatcher_trace import check_release_observations
                client_raw = (run_path/f"checkpoint.timer.{row['pid']}").read_text().splitlines()
                samples = check_release_observations(client_raw,timer_entry["request_release_samples"],
                                                     request_target,timer_entry["seen_ns"])
            decision_read = None
            if "owner_decision_read_samples" in timer_entry:
                from dispatcher_trace import check_decision_observations
                if not cover or samples is None:
                    raise ValueError("decision samples require an enrolled cover release")
                decision_read = check_decision_observations(client_raw,timer_entry["owner_decision_read_samples"],
                    request_target-1_000_000_000,samples["entry"])
            source_reads["request_release_timing"] = request_release_timing(
                trace,origin,request_target,timer_seen=timer_entry["seen_ns"],samples=samples,
                owner_before_send=owner_record.get("prompt_reply_start_ns") if cover else None,
                owner_reply=(owner_record["prompt_query_ns"],owner_record["prompt_decision_ns"]) if cover else None,
                decision_read=decision_read)
            ends = {}
            for phase in trace["phases"]:
                name = phase["phase"]
                last = send_indices(trace,name)[1]
                ends[name] = origin + trace["observer_monotonic_brackets_ns"][last][1]
            source_reads["pipe_return_delays"] = pipe_return_delays(reads, stage, frame_send_ends=ends)
    if pins.name in POSTFORK_PROFILES and not source_reads.get("public_pipe_after_sender_fork"):
        raise ValueError("post-fork profile requires both process births before public pipe creation")
    if (framed or pins.name in POSTFORK_PROFILES) and not source_reads.get("duplicated_pipe_guard"):
        raise ValueError("framed decoder requires its enrolled public pipe and retirement guard")
    departure = {}
    if any(k.startswith("departure_") for k in run):
        from enclave_departure import replay as replay_departure
        lifetime = public_lifetime_seconds(pins.name)
        if lifetime is None:
            raise ValueError("departure observation on a different profile")
        # Both are CLOCK_MONOTONIC on the capture host. A fixed time-namespace
        # offset cancels in the duration. No guest clock enters this check.
        start = summary.get("request_trace_origin_ns", event["start_ns"])
        finish = max(eof, stage["writer_close_end_ns"])
        departure["enclave_departure"] = replay_departure(run, lifetime, session_window=(start, finish))
    if pins.name in FIXED_ROUND_PROFILES:
        departure["addressed_reads"] = (reads,event["observed_ns"])
    return dict(module=module, setup=public_setup, **departure, **source_reads, challenge=frames['challenge'], cutoff_seconds=summary['checkpoint_seconds'],
                private_notification=has_private_notification, receipt=receipt, writer_bytes=stage['bytes'], delivered=delivered,
                clock='checkpoint_clock_origin_ns' in summary, measured='publication_ns' in event,
                counted='queued_before_wait' in reads)


def replay_captures(image, verifier, client, encoder, runs, fixture_case='boundary64',
                    private_prompt=None, reference_binary=None, reference_checkpoint=None, candidate_profile=None, campaign=None,
                    require_private_notification=False, addressed_exit_helper=None, private_record=None, require_closed_source=False,
                    require_prearmed_output=False, require_guard_pipe=False, require_receipt_timer=False,
                    require_request_release_samples=False, require_owner_decision_read=False, require_owner_admission_helper=False, require_both_receipt_wait=False, require_sidecar_slot=False, require_combined_publication_timer=False, compare_pipe_windows=False, require_common_sidecar_report=False, require_genuine_writer_cost=False, require_sidecar_writer_cost=False, require_presealed_sidecar=False, require_prelaunched_sidecar=False):
    if require_genuine_writer_cost and ("genuine" not in runs or candidate_profile != COMMON_REFUSAL_RECIPIENT):
        raise ValueError("genuine writer cost requires a common-refusal genuine capture")
    if not runs or not runs.keys() <= {"genuine", "cover"}:
        raise ValueError("expected a genuine or cover capture, or both")
    pins = candidate(candidate_profile)
    if addressed_exit_helper is None and pins.name == COMMON_REFUSAL_RECIPIENT and "cover" in runs:
        from addressed_reference import GATED_EXIT
        reference_report = runs["cover"]/"session/addressed-reference.json"
        if reference_report.is_file() and json.loads(reference_report.read_bytes()).get("addressed_exit_sha256") == GATED_EXIT:
            addressed_exit_helper = client.with_name("v3-addressed-gate")
    if pins.name in FRAMED_PROFILES:
        gate_name, gate_pin = framed_gate(pins.name)
        if addressed_exit_helper is None:
            addressed_exit_helper = client.with_name(gate_name)
        if digest(addressed_exit_helper) != gate_pin:
            raise ValueError("different framed recipient decoder")
    elif addressed_exit_helper is not None and (pins.name not in UNIFORM_EXCHANGE_PROFILES or "cover" not in runs):
        raise ValueError("addressed exit replay requires the uniform exchange cover")
    campaign_attempts = {}
    if campaign is not None:
        from audit_campaign import attempt_id
        campaign_attempts = {role: attempt_id(campaign, path, candidate_role=role, candidate_profile=pins.name, require_completion=True)
                             for role, path in runs.items()}
    verifier = verifier.resolve(strict=True)
    if digest(verifier) != VERIFIER or digest(encoder) != pins.encoder:
        raise ValueError('different enrolled verifier or candidate encoder')
    if pins.name in FRAMED_PROFILES:
        from check_genuine_frame import check as check_producer
        from check_uniform_header import check_header
        from check_uniform_unpack import check_unpack
        from check_reply_output import check as check_decoder
        from sidecar_writer_cost import DECODER_COST
        if check_decoder(addressed_exit_helper) != DECODER_COST:
            raise ValueError("different framed recipient native gate or decoder")
        if pins.name in DIRECT_FRAME_PROFILES:
            check_producer(client, joined=True, direct=True)
        else:
            check_producer(client, joined=pins.name in JOINED_FRAMED_PROFILES)
        framed_image = Image(client.resolve(strict=True),pins.client)
        check_header(framed_image,fixed_unpack=True)
        check_unpack(framed_image)
        if pins.name in DIRECT_FRAME_PROFILES:
            from contextlib import redirect_stdout
            from check_admitted_ordering import check as check_tokenizer
            with redirect_stdout(sys.stderr):
                check_tokenizer(client.resolve(strict=True), direct_framed=True)
    else:
        check_selector(Image(client.resolve(strict=True),pins.client),supervised=pins.name in SUPERVISED_IMAGES, fixed_round=pins.name in FIXED_ROUND_PROFILES,
                       uniform_publication=pins.name == UNIFORM_PUBLICATION_RECIPIENT,
                       uniform_qualification=pins.name == UNIFORM_QUALIFICATION_RECIPIENT,
                       uniform_unpack=pins.name == UNIFORM_UNPACK_RECIPIENT,
                       uniform_exchange=pins.name in UNIFORM_EXCHANGE_PROFILES,
                       uniform_decode=pins.name in UNIFORM_DECODE_PROFILES,
                       allocation_free_withheld=pins.name == ALLOCATION_FREE_WITHHELD_RECIPIENT,
                       common_refusal=pins.name == COMMON_REFUSAL_RECIPIENT)
    if pins.name in MEASURED_IMAGES:
        from addressed_reference import digest_size
        measured = supervised_evidence(pins.name)["image"]
        if digest_size(image) != (pins.image, measured["image_bytes"]):
            raise ValueError("different supervised candidate EIF")
    else:
        measured = measured_image(image)
    record = None
    if private_record is not None:
        if pins.name not in UNIFORM_DECODE_PROFILES or "cover" not in runs or private_prompt is not None:
            raise ValueError("fixed private file requires the uniform decode cover and one prompt source")
        from trusted_mailbox_epoch import read_fixed_prompt_file
        record = read_fixed_prompt_file(private_record)
        # The raw oracle's 65th byte serves exclusively as an overlength probe.
        # Use the fixture byte when available to compare paired inputs below.
        fixture = FIXTURE_CASES[fixture_case][0].encode()
        protected = record[1:1+record[0]] if record[0] <= 64 else record[1:] + (fixture[64:65] or b"\0")
    else:
        protected = private_input(private_prompt, pins.name) if private_prompt is not None else None
    if "cover" in runs and pins.name in FIXED_ROUND_PROFILES:
        if reference_binary is None or digest(reference_binary) != supervised_evidence(pins.name)["reference"]["sha256"]:
            raise ValueError("fixed-round cover replay requires its enrolled reference")
    if "cover" not in runs and protected is not None and protected != FIXTURE_CASES[fixture_case][0].encode():
        raise ValueError("private prompt differs from genuine fixture input")
    addressed_prompt = protected if protected is not None else FIXTURE_CASES['boundary64'][0].encode()
    if "cover" in runs and pins.name in UNIFORM_DECODE_PROFILES:
        import subprocess
        from trusted_mailbox_epoch import preloaded_record
        raw = subprocess.run([encoder, "encode-input"], input=addressed_prompt, capture_output=True, check=True, timeout=15)
        fixed = subprocess.run([reference_binary, "encode-input"], input=record if record is not None else preloaded_record(addressed_prompt),
                               capture_output=True, check=True, timeout=15)
        if len(raw.stdout) != 1052 or fixed.stdout != raw.stdout:
            raise ValueError("owner record and raw encoder produced different requests")
    if fixture_case == "refused65":
        import subprocess
        fixture = FIXTURE_CASES[fixture_case][0].encode()
        if pins.name not in UNIFORM_EXCHANGE_PROFILES or ("cover" in runs and addressed_prompt != fixture):
            raise ValueError("refused replay requires the enrolled exchange and its private fixture")
        encoded = subprocess.run([encoder, "encode-input"], input=fixture, capture_output=True, check=True, timeout=15)
        if encoded.stdout != bytes(1052):
            raise ValueError("the enrolled encoder did not refuse the private fixture")
    if len(runs) == 2 and addressed_prompt != FIXTURE_CASES[fixture_case][0].encode():
        raise ValueError('genuine and addressed fixture inputs differ')
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        tools = module_tools(work)
        arms = {}
        for role,run in runs.items():
            folder, summary = session_view(run,work/role,pins.client,measured)
            arms[role] = check_arm(run,folder,summary,role,fixture_case,measured,verifier,work,tools,
                                   protected,reference_binary,reference_checkpoint,candidate_profile,addressed_exit_helper,
                                   **({"fixed_prompt_file":True} if role=="cover" and record is not None else {}),
                                   **({"compare_pipe_windows":True} if compare_pipe_windows else {}),
                                   **({"require_genuine_writer_cost":True} if require_genuine_writer_cost and role=="genuine" else {}))
    if compare_pipe_windows and (len(arms)!=2 or any("pipe_release_windows" not in arm for arm in arms.values())
                                 or arms["genuine"]["delivered"] != arms["cover"]["delivered"]):
        raise ValueError("kernel probe comparison requires paired guarded pipes and equal released bytes")
    if require_sidecar_writer_cost:
        from sidecar_writer_cost import check as check_sidecar_cost
        cover = arms.get("cover", {})
        if addressed_exit_helper is None or "reported_sidecar_exit" not in cover:
            raise ValueError("sidecar cost requires an enrolled helper and its common completion report")
        pid, status = cover["reported_sidecar_exit"]
        rows = (runs["cover"]/f"checkpoint.timer.{pid}").read_text().splitlines()
        from addressed_reference import BALANCED_GATE, GATED_IMAGES
        pin = digest(addressed_exit_helper)
        gated = pin in GATED_IMAGES
        if gated:
            from check_reply_output import check as check_decoder
            from sidecar_writer_cost import DECODER_COST
            if check_decoder(addressed_exit_helper) != DECODER_COST:
                raise ValueError("different gated decoder cost")
        cover["sidecar_writer_cost"] = check_sidecar_cost(rows, len(cover["delivered"].encode()), status, gated=gated, balanced=pin == BALANCED_GATE)
    if require_prelaunched_sidecar and not (arms.get("cover", {}).get("prelaunched_sidecar")
                                           and arms["cover"].get("duplicated_pipe_guard")):
        raise ValueError("expected a gated decoder forked before the enrolled client and addressed pipe")
    if require_presealed_sidecar and "presealed_sidecar_fd" not in arms.get("cover", {}):
        raise ValueError("missing prelaunch sidecar seal and decoder inheritance")
    if require_common_sidecar_report and not arms.get("cover",{}).get("common_sidecar_report"):
        raise ValueError("missing common sidecar completion report")
    if require_sidecar_slot and "sidecar_slot_ns" not in arms.get("cover",{}):
        raise ValueError("missing fixed-width cover sidecar slot")
    if require_both_receipt_wait and not all("sender_exit_read_set" in arm for arm in arms.values()):
        raise ValueError("missing sender exit read set for both receipt values")
    if require_owner_admission_helper and "owner_admission" not in arms.get("cover",{}):
        raise ValueError("missing enrolled fixed-work owner admission trace")
    if require_owner_decision_read and "read_samples_relative_to_target_ns" not in (
            arms.get("cover",{}).get("request_release_timing",{}).get("owner_reply",{})):
        raise ValueError("missing enrolled owner decision read samples")
    if require_request_release_samples and not all(
            "release_trace_samples_relative_to_target_ns" in arm.get("request_release_timing",{}) for arm in arms.values()):
        raise ValueError("missing enrolled client sleep samples")
    if require_combined_publication_timer and not all(arm.get("combined_publication_timer") for arm in arms.values()):
        raise ValueError("missing combined receipt and publication wait")
    if require_receipt_timer and not all(arm.get("receipt_visibility_timer") for arm in arms.values()):
        raise ValueError("missing verified receipt visibility timer")
    if require_guard_pipe and not all(arm.get("duplicated_pipe_guard") for arm in arms.values()):
        raise ValueError("missing verified output pipe guard duplication")
    if require_prearmed_output and not all(arm.get("prearmed_output_deadlines") for arm in arms.values()):
        raise ValueError("missing verified prearmed output deadlines")
    if require_closed_source and not all("closed_source_reads" in arm for arm in arms.values()):
        raise ValueError("missing verified closed source reads")
    if require_private_notification and not all(arm.get("private_notification") for arm in arms.values()):
        raise ValueError("missing private notification binding")
    if len(arms) == 1:
        (role,arm), = arms.items()
        result = dict(profile=pins.name, role=role, image_sha256=pins.image, signed_module=arm["module"],
                      challenge_sha256=hashlib.sha256(arm["challenge"]).hexdigest(),
                      setup=arm["setup"], cutoff_seconds=arm["cutoff_seconds"], readiness=arm["receipt"],
                      shared_checkpoint_clock=arm["clock"], measured_publication=arm["measured"], counted_reads=arm["counted"])
        if addressed_exit_helper is not None:
            result["addressed_exit_sha256"] = digest(addressed_exit_helper)
        if "genuine_frame_decoder" in arm:
            result["genuine_frame_decoder"] = arm["genuine_frame_decoder"]
        if "genuine_writer_cost" in arm:
            result["genuine_writer_cost"] = arm["genuine_writer_cost"]
        if "sidecar_writer_cost" in arm:
            result["sidecar_writer_cost"] = arm["sidecar_writer_cost"]
        if arm.get("prelaunched_sidecar"):
            result["prelaunched_sidecar"] = True
        if "presealed_sidecar_fd" in arm:
            result["presealed_sidecar_fd"] = arm["presealed_sidecar_fd"]
        if arm.get("common_sidecar_report"):
            result["common_sidecar_report"] = True
        if "sidecar_slot_ns" in arm:
            result["sidecar_slot_ns"] = arm["sidecar_slot_ns"]
        if "sender_exit_read_set" in arm:
            result["sender_exit_read_set"] = arm["sender_exit_read_set"]
        if "owner_admission" in arm:
            result["owner_admission"] = arm["owner_admission"]
        if "owner_helper_exit" in arm:
            result["owner_helper_exit"] = arm["owner_helper_exit"]
        if role == "cover" and arm.get("shared_owner_reply_buffer"):
            result["shared_owner_reply_buffer"] = True
        if arm.get("public_pipe_after_sender_fork"):
            result["public_pipe_after_sender_fork"] = True
        if arm.get("duplicated_pipe_guard"):
            result["duplicated_pipe_guard"] = True
        if arm.get("combined_publication_timer"):
            result["combined_publication_timer"] = arm["combined_publication_timer"]
        if arm.get("receipt_visibility_timer"):
            result["receipt_visibility_timer"] = True
        if arm.get("prearmed_output_deadlines"):
            result["prearmed_output_deadlines"] = True
        if "fixed_pipe_reader" in arm:
            result["fixed_pipe_reader"]=arm["fixed_pipe_reader"]
        if "stage_width_source" in arm:
            result["stage_width_source"] = arm["stage_width_source"]
        if "native_stage_instructions" in arm:
            result["native_stage_instructions"] = arm["native_stage_instructions"]
        if "closed_source_reads" in arm:
            result["closed_source_reads"] = arm["closed_source_reads"]
        if "recipient_raw_poll_masks" in arm:
            result["recipient_raw_poll_masks"] = arm["recipient_raw_poll_masks"]
        if "request_release_timing" in arm:
            result["request_release_timing"] = arm["request_release_timing"]
        if "pipe_return_delays" in arm:
            result["pipe_return_delays"] = arm["pipe_return_delays"]
        if arm.get("private_notification"):
            result["private_notification_directory"] = True
        if "enclave_departure" in arm:
            from enclave_departure import readiness_and_absence
            threshold = public_lifetime_seconds(pins.name) * 1_000_000_000
            result["threshold_ns_from_host_launch"] = threshold
            result["readiness_and_absence"] = readiness_and_absence(arm["receipt"], arm["enclave_departure"], threshold)
        if campaign_attempts:
            result["campaign_attempt"] = campaign_attempts[role]
        return result
    result = paired_result(arms["genuine"],arms["cover"],profile=candidate_profile)
    if pins.name in POSTFORK_PROFILES:
        result["public_pipe_after_sender_fork"] = all(arm["public_pipe_after_sender_fork"] for arm in arms.values())
    if "genuine_frame_decoder" in arms["genuine"]:
        result["genuine_frame_decoder"] = arms["genuine"]["genuine_frame_decoder"]
    if compare_pipe_windows:
        from pipe_probe_windows import common_effect_schedule, compare, joint_origin_schedule
        if pins.name in POSTFORK_PROFILES:
            result["writer_close_lag"] = {role: arm["writer_close_lag"] for role, arm in arms.items()}
        for field, report in (("pipe_release_windows", "receipt_relative_kernel_probes"),
                              ("cutoff_pipe_windows", "cutoff_relative_kernel_probes")):
            left, right = arms["genuine"][field], arms["cover"][field]
            result[report] = compare(left, right, arms["genuine"]["delivered"].encode())
            result[report]["common_effect_schedule"] = common_effect_schedule(left, right)
        genuine, cover = arms["genuine"], arms["cover"]
        result["joint_origin_pipe_schedule"] = joint_origin_schedule(
            genuine["cutoff_pipe_windows"], cover["cutoff_pipe_windows"],
            genuine["receipt_after_cutoff_ns"], cover["receipt_after_cutoff_ns"])
    if "genuine_writer_cost" in arms["genuine"]:
        result["genuine_writer_cost"] = arms["genuine"]["genuine_writer_cost"]
    if "sidecar_writer_cost" in arms["cover"]:
        result["sidecar_writer_cost"] = arms["cover"]["sidecar_writer_cost"]
    if arms["cover"].get("prelaunched_sidecar"):
        result["prelaunched_sidecar"] = True
    if "presealed_sidecar_fd" in arms["cover"]:
        result["presealed_sidecar_fd"] = arms["cover"]["presealed_sidecar_fd"]
    if arms["cover"].get("common_sidecar_report"):
        result["common_sidecar_report"] = True
    if "sidecar_slot_ns" in arms["cover"]:
        result["sidecar_slot_ns"] = arms["cover"]["sidecar_slot_ns"]
    if any("sender_exit_read_set" in arm for arm in arms.values()):
        if not all("sender_exit_read_set" in arm for arm in arms.values()):
            raise ValueError("different sender exit wait modes in paired capture")
        result["sender_exit_read_set"] = {r:a["sender_exit_read_set"] for r,a in arms.items()}
    if "owner_admission" in arms["cover"]:
        result["owner_admission"] = arms["cover"]["owner_admission"]
    if "owner_helper_exit" in arms["cover"]:
        result["owner_helper_exit"] = arms["cover"]["owner_helper_exit"]
    if arms["cover"].get("shared_owner_reply_buffer"):
        result["shared_owner_reply_buffer"] = True
    if any(arm.get("duplicated_pipe_guard") for arm in arms.values()):
        if not all(arm.get("duplicated_pipe_guard") for arm in arms.values()):
            raise ValueError("different output pipe guard evidence in paired capture")
        result["duplicated_pipe_guard"] = True
    if any(arm.get("combined_publication_timer") for arm in arms.values()):
        if not all(arm.get("combined_publication_timer") for arm in arms.values()):
            raise ValueError("different publication wait modes in paired capture")
        result["combined_publication_timer"] = {r:a["combined_publication_timer"] for r,a in arms.items()}
    if any(arm.get("receipt_visibility_timer") for arm in arms.values()):
        if not all(arm.get("receipt_visibility_timer") for arm in arms.values()):
            raise ValueError("different receipt wait modes in paired capture")
        result["receipt_visibility_timer"] = True
    if any(arm.get("prearmed_output_deadlines") for arm in arms.values()):
        if not all(arm.get("prearmed_output_deadlines") for arm in arms.values()):
            raise ValueError("different output deadline modes in paired capture")
        result["prearmed_output_deadlines"] = True
    if "fixed_pipe_reader" in arms["genuine"]:
        result["fixed_pipe_reader"]={role:arm["fixed_pipe_reader"] for role,arm in arms.items()}
    if "stage_width_source" in arms["genuine"]:
        result["stage_width_source"] = {role:arm["stage_width_source"] for role,arm in arms.items()}
    if "native_stage_instructions" in arms["genuine"]:
        result["native_stage_instructions"] = {role:arm["native_stage_instructions"] for role,arm in arms.items()}
    if any("closed_source_reads" in arm for arm in arms.values()):
        if not all("closed_source_reads" in arm for arm in arms.values()):
            raise ValueError("different staged source modes in the paired capture")
        result["closed_source_reads"] = {role:arm["closed_source_reads"] for role,arm in arms.items()}
    if addressed_exit_helper is not None:
        result["addressed_exit_sha256"] = digest(addressed_exit_helper)
    if fixture_case == "refused65":
        if any(arm["delivered"] or arm["writer_bytes"] for arm in arms.values()):
            raise ValueError("refused input released addressed output")
        result["refusal"] = dict(prompt_bytes=len(addressed_prompt), cover_local_ticket=0,
                                 readiness={r: arm["receipt"] for r,arm in arms.items()},
                                 addressed_bytes={r: arm["writer_bytes"] for r,arm in arms.items()})
    if campaign_attempts:
        result["campaign_attempts"] = campaign_attempts
    return result


def replay_pair(image, verifier, client, encoder, genuine, cover, fixture_case='boundary64',
                private_prompt=None, reference_binary=None, reference_checkpoint=None, candidate_profile=None, campaign=None):
    return replay_captures(image, verifier, client, encoder, {"genuine": genuine, "cover": cover}, fixture_case,
                           private_prompt, reference_binary, reference_checkpoint, candidate_profile, campaign)


def paired_result(left,right,profile=None):
    pins=candidate(profile)
    if (left['module'] == right['module'] or left['challenge'] == right['challenge']
            or any(left[k] != right[k] for k in ('setup','cutoff_seconds','clock','measured','counted'))):
        raise ValueError('reused signed epoch, challenge or different public launch or instrumentation profile')
    if left.get("private_notification", False) != right.get("private_notification", False):
        raise ValueError("different notification directory settings")
    if ("enclave_departure" in left) != ("enclave_departure" in right):
        raise ValueError("different host departure observation settings")
    departure = {}
    if "enclave_departure" in left:
        from enclave_departure import readiness_and_absence
        lifetime = public_lifetime_seconds(pins.name)
        if lifetime is None:
            raise ValueError("departure comparison requires an enrolled public lifetime")
        threshold = lifetime * 1_000_000_000
        departure["enclave_departure"] = dict(genuine=left["enclave_departure"], cover=right["enclave_departure"])
        departure["readiness_and_absence"] = dict(
            threshold_ns_from_host_launch=threshold,
            genuine=readiness_and_absence(left["receipt"], left["enclave_departure"], threshold),
            cover=readiness_and_absence(right["receipt"], right["enclave_departure"], threshold))
    if pins.name in FIXED_ROUND_PROFILES:
        from dispatcher_reads import receipt_cursor_windows, receipt_schedule_fit
        args = (*left["addressed_reads"], *right["addressed_reads"])
        departure["receipt_relative_reads"] = dict(
            returned_bytes=receipt_cursor_windows(*args),
            returned_widths_and_eof=receipt_cursor_windows(*args,return_prefix=True),
            schedule_fit=receipt_schedule_fit(*args))
    if "recipient_raw_poll_masks" in left and "recipient_raw_poll_masks" in right:
        departure["recipient_raw_poll_masks"] = dict(genuine=left["recipient_raw_poll_masks"],
                                                    cover=right["recipient_raw_poll_masks"])
    if "request_release_timing" in left and "request_release_timing" in right:
        departure["request_release_timing"] = dict(genuine=left["request_release_timing"],
                                                  cover=right["request_release_timing"])
    if "pipe_return_delays" in left and "pipe_return_delays" in right:
        from dispatcher_reads import paired_pipe_delays
        departure["pipe_return_delays"] = paired_pipe_delays(left["pipe_return_delays"], right["pipe_return_delays"])
    match = all(left[k] == right[k] for k in ('receipt','writer_bytes','delivered'))
    return dict(profile=pins.name,image_sha256=pins.image,client_sha256=pins.client,encoder_sha256=pins.encoder,
                signed_modules=dict(genuine=left['module'],cover=right['module']),
                cutoff_seconds=left['cutoff_seconds'],same_observed_outcome=match,
                **({'private_notification_directory': True} if left.get('private_notification') else {}), **departure)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ('image','verifier','client','encoder'):
        cli.add_argument(name,type=Path)
    cli.add_argument('first_run',type=Path,metavar='RUN')
    cli.add_argument('second_run',type=Path,nargs='?',metavar='SECOND_RUN')
    cli.add_argument('--require-sidecar-writer-cost', action='store_true',
                     help='verify the reported cover decoder write cursor and its instruction cost through exit')
    cli.add_argument('--require-genuine-writer-cost', action='store_true',
                     help='verify the common-refusal genuine writer cursor and report its instruction costs')
    cli.add_argument('--require-common-sidecar-report', action='store_true',
                     help='require the fixed-width cover decoder completion report and matching traced exit')
    cli.add_argument('--require-sidecar-slot', action='store_true',
                     help='require the common fixed-width record handoff on the cover')
    cli.add_argument('--require-both-receipt-wait', action='store_true',
                     help='require the authenticated sender exit wait for either receipt value on every arm')
    cli.add_argument('--require-owner-admission-helper', action='store_true',
                     help='require the enrolled one-byte cover admission helper and its pipe transfers')
    cli.add_argument("--require-prelaunched-sidecar", action="store_true",
                     help="verify the gated decoder's birth before the enrolled client")
    cli.add_argument('--require-presealed-sidecar', action='store_true',
                     help='require the sidecar executable seal before supervisor threads and its inherited child fd')
    cli.add_argument('--require-owner-decision-read', action='store_true',
                     help='require live observations of the cover client reading the admission byte')
    cli.add_argument('--require-request-release-samples', action='store_true',
                     help='require live trace observations of native request sleep entry and return for every role')
    cli.add_argument('--compare-pipe-windows', action='store_true',
                     help='compare feasible kernel replies at equal offsets from receipt and from the public cutoff')
    cli.add_argument('--require-combined-publication-timer', action='store_true',
                     help='require one verified wait for receipt visibility and the public publication target')
    cli.add_argument('--require-receipt-timer', action='store_true',
                     help='require one timer wait for the qualified receipt on every role')
    cli.add_argument('--require-guard-pipe', action='store_true',
                     help='require the guard to originate from the enrolled output pipe writer')
    cli.add_argument('--require-prearmed-output', action='store_true',
                     help='require raw absolute kernel timer evidence for publication and EOF')
    cli.add_argument('--require-closed-source', action='store_true',
                     help='require the closed pipe and both fixed read requests on every role')
    cli.add_argument('--require-private-notification', action='store_true',
                     help='require the supervisor observation of a mode-0700 readiness socket directory')
    cli.add_argument('--single-role',choices=('genuine','cover'),help='replay one completed attempt independently')
    cli.add_argument('--candidate-profile',choices=(PROFILE,*MEASURED_IMAGES),help='require this enrolled profile for every capture')
    cli.add_argument('--campaign',type=Path,help='bind each replayed capture to its reserved candidate attempt')
    cli.add_argument('--fixture-case',choices=FIXTURE_CASES,default='boundary64')
    for name in ('private-prompt','private-record','reference-binary','reference-checkpoint','addressed-exit-helper'):
        cli.add_argument('--'+name,type=Path)
    args = vars(cli.parse_intermixed_args())
    role = args.pop("single_role")
    paths = [args.pop("first_run")]
    second = args.pop("second_run")
    if second is not None:
        paths.append(second)
    roles = (role,) if role else ("genuine", "cover")
    if len(paths) != len(roles):
        cli.error("supply one RUN with --single-role or two ordered RUNs for a pair")
    print(json.dumps(replay_captures(runs=dict(zip(roles,paths)), **args), indent=2))
