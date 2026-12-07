"""Replay both public timerfd gates in a closed-source staging capture."""
import re
import select

from dispatcher_reads import demand
from prearmed_trace import CLOSE, CREATE, SET


def recipient_polls(rows, fd, masks):
    """Match each enrolled pipe read to the main thread's preceding poll."""
    requested = re.compile(rf"poll\(\[\{{fd={fd}, events=POLLIN\}}\], 1, \d+\)\s+= (.*)")
    returned = re.compile(rf"1 \(\[\{{fd={fd}, revents=(POLLIN|POLLHUP|POLLIN\|POLLHUP)\}}\]\)")
    values = {"POLLIN": select.POLLIN, "POLLHUP": select.POLLHUP,
              "POLLIN|POLLHUP": select.POLLIN | select.POLLHUP}
    events = []
    state = None
    for row in rows:
        if row.startswith(("poll(", "ppoll(")) and re.search(rf"\bfd={fd}\b",row):
            call = requested.fullmatch(row)
            if not call or isinstance(state,int):
                raise ValueError("unexpected recipient poll descriptor, demand or order")
            result = returned.fullmatch(call[1])
            if result:
                state = values[result[1]]
            elif re.fullmatch(r"\? ERESTART_RESTARTBLOCK \(Interrupted by signal\)",call[1]):
                # Older strace filters omit restart_syscall and its return.
                state = "restart"
            elif call[1].startswith("-1 EINTR "):
                state = "retry"
            else:
                raise ValueError("unexpected recipient poll result")
        elif row.startswith((f"read({fd:#x},",f"readv({fd:#x},")):
            index=len(events)
            if index>=len(masks) or state in (None,"retry"):
                raise ValueError("recipient read lacks a preceding poll")
            if isinstance(state,int) and state!=masks[index]:
                raise ValueError("reported recipient mask differs from raw poll")
            events.append(state if isinstance(state,int) else None)
            state=None
    if state is not None or len(events)!=len(masks):
        raise ValueError("incomplete recipient poll and read sequence")
    return events


def check(capture, supervisor_pid, stage, guard, cumulative_bytes=None):
    return check_details(capture, supervisor_pid, stage, guard, cumulative_bytes)["duplicated_pipe_guard"]


def single_guard_restart(rows, fd):
    """Recover a one-descriptor guard poll whose kernel restart returns readiness."""
    interrupted=r"\? ERESTART_RESTARTBLOCK \(Interrupted by signal\)"
    call=rf"poll\(\[\{{fd={fd}, events=POLLIN\}}\], 1, -1\)\s+= {interrupted}"
    starts=[i for i,r in enumerate(rows) if r.startswith(("poll(","ppoll("))]
    if len(starts)!=1 or not re.fullmatch(call,rows[starts[0]]):
        raise ValueError("missing single guarded timer poll")
    start=starts[0]
    i=start+1
    resume=r"restart_syscall\(<\.\.\. resuming interrupted poll \.\.\.>\)\s+= "
    while i<len(rows) and re.fullmatch(resume+interrupted,rows[i]):
        i+=1
    if i==len(rows) or not re.fullmatch(resume+"1",rows[i]):
        raise ValueError("missing successful guarded timer restart")
    return start,i


def check_reader_signal_mask(report, rows):
    slots=report["fixed_pipe_physical_reads"]
    first=slots[0].get("count_start_ns",slots[0]["select_start_ns"])
    last=slots[-1]["end_ns"]

    def clock_index(ns):
        sec,nsec=divmod(ns,10**9)
        pattern=rf"clock_gettime\(CLOCK_MONOTONIC, \{{tv_sec={sec}, tv_nsec=0*{nsec}\}}\)\s+= 0"
        indices=[i for i,row in enumerate(rows) if re.fullmatch(pattern,row)]
        if len(indices)!=1:
            raise ValueError("missing fixed reader bracket clock")
        return indices[0]

    before,after=clock_index(first),clock_index(last)
    changes=[(i,line) for i,line in enumerate(rows) if line.startswith("rt_sigprocmask(")]
    previous=next((line for i,line in reversed(changes) if i<before),"")
    following=next((line for i,line in changes if i>after),"")
    block=re.fullmatch(r"rt_sigprocmask\(SIG_BLOCK, \[CHLD\], \[([^\]]*)\], 8\)\s+= 0",previous)
    restore=re.fullmatch(r"rt_sigprocmask\(SIG_SETMASK, \[([^\]]*)\], \[([^\]]*)\], 8\)\s+= 0",following)
    if (not block or not restore or any(before<=i<=after for i,_ in changes)
            or set(block[1].split())!=set(restore[1].split())
            or set(restore[2].split())!=set(block[1].split())|{"CHLD"}):
        raise ValueError("fixed reader SIGCHLD mask and restoration do not bracket the four probes")


def enrolled_reader(profile,report,answer,stage,guard):
    from canonical_candidate_profile import FIXED_READER_RECIPIENT
    fields={"fixed_pipe_reader_sha256","fixed_pipe_binding","fixed_pipe_physical_reads"}
    if profile != FIXED_READER_RECIPIENT:
        if fields.intersection(report):
            raise ValueError("fixed reader evidence outside its enrolled profile")
        return None
    from hashlib import sha256
    from fixed_pipe_reads import IMAGE, PIN, replay_report
    if sha256(IMAGE.read_bytes()).hexdigest() != PIN:
        raise ValueError("fixed reader executable digest differs from enrollment")
    if not fields <= report.keys() or replay_report(report) != answer:
        raise ValueError("missing or inconsistent fixed reader answer")
    binding=report["fixed_pipe_binding"]
    if (binding["deadline_ns"] != stage["receipt_wait_deadline_ns"]
            or binding["format_begin_ns"] < max(stage["writer_close_end_ns"],guard["end_ns"])):
        raise ValueError("fixed reader deadline or formatting before writer and guard teardown")
    return report


def check_details(capture, supervisor_pid, stage, guard, cumulative_bytes=None, *, poll_masks=None,
                  prelaunched_decoder_pid=None, prelaunched_sender_pid=None, fixed_reader=None):
    def rows(tid):
        return [r for r in (capture/f"checkpoint.timer.{tid}").read_text().splitlines()
                if not r.startswith("--- ")]

    parent = rows(supervisor_pid)
    def wait(fd, tid, target, combined=False):
        starts = [i for i, row in enumerate(parent) if "CLONE_FILES" in row and "CLONE_THREAD" in row
                  and re.fullmatch(rf"clone(?:3)?\(.*\)\s+= {tid}", row)]
        if len(starts) != 1:
            raise ValueError("missing enrolled timer worker")
        start = starts[0]
        creates = [i for i,row in enumerate(parent[:start]) if (m := CREATE.fullmatch(row)) and int(m[1]) == fd]
        if not creates:
            raise ValueError("missing monotonic timer creation before worker start")
        created = creates[-1]
        closed = next((i for i in range(created+1,len(parent))
                       if (m := CLOSE.fullmatch(parent[i])) and int(m[1]) == fd), len(parent))
        arms = [i for i in range(created+1,closed) if parent[i].startswith(f"timerfd_settime({fd},")]
        if not (len(arms) in ((1,2) if combined else (1,)) and arms[-1] < start < closed < len(parent)):
            raise ValueError("deadline must be armed once before starting the worker")
        arm = SET.fullmatch(parent[arms[0]])
        if arm is None or int(arm[2])*10**9 + int(arm[3]) != target:
            raise ValueError("different absolute monotonic deadline")
        thread = rows(tid)
        if combined:
            cancel = stage["receipt_cancel_fd"]
            extra = rf", \{{fd={cancel}, events=POLLIN\}}"
            count = 2
        else:
            extra, count = "", 1
        polls = [i for i,row in enumerate(thread) if re.fullmatch(
            rf"poll\(\[\{{fd={fd}, events=POLLIN\}}{extra}\], {count}, -1\)\s+= 1 \(\[\{{fd={fd}, revents=POLLIN\}}\]\)", row)]
        if not polls and fixed_reader is not None and tid==stage["retirement_tid"] and not combined:
            begin,end=single_guard_restart(thread,fd)
            return start,thread[:begin],thread[end+1:]
        if len(polls) != 1:
            raise ValueError("missing successful absolute timer wait")
        return start, thread[:polls[0]], thread[polls[0]+1:]

    publication = stage["publication_timer_fd"]
    retirement = stage["retirement_timer_fd"]
    guard_fd = stage["retirement_guard_fd"]
    if (len({publication,retirement,guard_fd,stage["closed_source_fd"]}) != 4
            or len({supervisor_pid,stage["closed_source_tid"],stage["retirement_tid"]}) != 3):
        raise ValueError("aliased public timer, pipe or worker")
    combined = "combined_timer_floor_ns" in stage
    target = stage["receipt_wait_deadline_ns"] if combined else stage["target_ns"]
    pub_start, before, after = wait(publication, stage["closed_source_tid"], target, combined)
    if sum(row.startswith("read(") for row in before) != 2 or not any(row.startswith("write(") for row in after):
        raise ValueError("publication deadline does not separate source reads from output")
    writes = [row for row in after if row.startswith("write(")]
    guard_start, before, after = wait(retirement, stage["retirement_tid"], guard["target_ns"])
    if (not after or not re.fullmatch(rf"close\({guard_fd}\)\s+= 0", after[0])
            or any(row.startswith(f"close({guard_fd})") for row in before)):
        raise ValueError("guard did not close after its own deadline")
    if not any(row.startswith("pipe2(") for row in parent):
        if prelaunched_decoder_pid is not None or prelaunched_sender_pid is not None:
            raise ValueError("missing staged pipe creation after decoder launch")
        return {"duplicated_pipe_guard": False}
    # The original descriptor numbers come from the syscalls themselves.
    # Bind the writer used after the gate to the one whose duplicate delays EOF.
    write = re.match(r"write\((0x[0-9a-f]+),", writes[0]) if len(writes) == 1 else None
    if write is None:
        raise ValueError("missing unique staged pipe writer")
    writer = int(write[1],16)
    duplicates = [i for i,row in enumerate(parent[:guard_start]) if re.fullmatch(
        rf"fcntl\({writer}, F_DUPFD_CLOEXEC, 0\)\s+= {guard_fd}", row)]
    if not duplicates or writer == guard_fd:
        raise ValueError("guard was not duplicated from the staged pipe writer")
    dup = duplicates[-1]
    pipes = [(i,m) for i,row in enumerate(parent[:dup]) if (m := re.fullmatch(
        rf"pipe2\(\[(\d+), {writer}\], O_CLOEXEC\)\s+= 0", row))]
    if not pipes:
        raise ValueError("staged writer was not created as the write end of a pipe")
    pipe, created = pipes[-1]
    if prelaunched_sender_pid is not None and (prelaunched_decoder_pid is None
            or prelaunched_sender_pid in (prelaunched_decoder_pid, supervisor_pid)):
        raise ValueError("invalid prelaunched sender and decoder identities")
    for role, pid in (("decoder", prelaunched_decoder_pid), ("sender", prelaunched_sender_pid)):
        if pid is None:
            continue
        calls = r"(?:vfork|fork)\(\)"
        if role == "sender":
            calls = rf"(?:{calls}|clone\(child_stack=0x[0-9a-f]+, flags=CLONE_VM\|CLONE_VFORK\|SIGCHLD\))"
        births = [i for i,row in enumerate(parent) if re.fullmatch(rf"(?:fork|vfork|clone3?)\(.*\)\s+= {pid}", row)]
        if len(births) != 1 or births[0] >= pipe or not re.fullmatch(rf"{calls}\s+= {pid}", parent[births[0]]):
            raise ValueError(f"{role} must fork before the addressed pipe exists")
    if not pipe < dup < guard_start < pub_start or len({int(created[1]),writer,guard_fd}) != 3:
        raise ValueError("invalid staged pipe and guard setup order")
    for fd, start, finish in ((writer,pipe,pub_start),(guard_fd,dup,guard_start)):
        if any((m := CLOSE.fullmatch(row)) and int(m[1]) == fd for row in parent[start+1:finish]):
            raise ValueError("staged descriptor closed during setup")
    result = {"duplicated_pipe_guard": True}
    if prelaunched_sender_pid is not None:
        result["public_pipe_after_sender_fork"] = True
    if cumulative_bytes is not None:
        reader = int(created[1])
        close = next((i for i in range(pipe+1,len(parent))
                      if (m := CLOSE.fullmatch(parent[i])) and int(m[1]) == reader), None)
        if close is None or close <= pub_start:
            raise ValueError("missing enrolled read-end lifetime")
        calls = [row for row in parent[pipe+1:close] if row.startswith((f"read({reader:#x},", f"readv({reader:#x},"))]
        if fixed_reader is not None:
            from fixed_pipe_reads import DEMANDS, check_trace
            binding=fixed_reader["fixed_pipe_binding"]
            if binding["fd"]!=reader or binding["tid"]!=supervisor_pid or len(calls)!=len(DEMANDS):
                raise ValueError("fixed reads do not use the enrolled recipient pipe and thread")
            window=parent[pipe+1:close]
            counts=check_trace(fixed_reader,window)
            check_reader_signal_mask(fixed_reader,window)
            physical_masks=[slot["poll_mask"] for slot in fixed_reader["fixed_pipe_physical_reads"]]
            observed=recipient_polls(window,reader,physical_masks)
            logical=counts["first_eof_slot"]+1
            if poll_masks!=observed[:logical]:
                raise ValueError("fixed recipient polls differ from the logical first-EOF history")
            result["recipient_raw_poll_masks"]=observed[:logical]
            result["fixed_pipe_reader"]=dict(sha256=fixed_reader["fixed_pipe_reader_sha256"],**counts)
        else:
            widths = [end - start for start,end in zip([0]+cumulative_bytes,cumulative_bytes)] + [0]
            if len(calls) != len(widths):
                raise ValueError("different number of enrolled recipient reads")
            for i,(call,width) in enumerate(zip(calls,widths)):
                raw_width = hex(width) if width else "0"
                if not re.fullmatch(rf"read\({reader:#x}, 0x[0-9a-f]+, {demand(i):#x}\)\s+= {raw_width}", call):
                    raise ValueError("recipient read differs from the enrolled pipe demand or return")
            if poll_masks is not None:
                result["recipient_raw_poll_masks"] = recipient_polls(parent[pipe+1:close],reader,poll_masks)
    return result


def check_receipt_timer(capture, reader, stage, delay_ns):
    """Bind the stage's one receipt wait to installation by the enrolled reader."""
    def rows(tid):
        return [row for row in (capture/f"checkpoint.timer.{tid}").read_text().splitlines()
                if not row.startswith("--- ")]

    fd, cancel = stage["receipt_timer_fd"], stage["receipt_cancel_fd"]
    combined = "combined_timer_floor_ns" in stage
    descriptors = {fd, cancel, stage["retirement_timer_fd"], stage["closed_source_fd"], reader["fd"]}
    if (len(descriptors) != 5
            or (combined and (stage["publication_timer_fd"] != fd
                              or stage["combined_timer_floor_ns"] != stage["target_ns"]))
            or (not combined and stage["publication_timer_fd"] in descriptors)):
        raise ValueError("aliased receipt timer or stage descriptor")
    parent = rows(reader["pid"])
    tid = stage["closed_source_tid"]
    starts = [i for i,r in enumerate(parent) if "CLONE_FILES" in r and "CLONE_THREAD" in r
              and re.fullmatch(rf"clone(?:3)?\(.*\)\s+= {tid}", r)]
    if len(starts) != 1:
        raise ValueError("missing receipt timer worker")
    start, = starts
    creates = [i for i,r in enumerate(parent[:start]) if (m := CREATE.fullmatch(r)) and int(m[1]) == fd]
    if not creates:
        raise ValueError("missing receipt timer creation")
    created = creates[-1]
    close = next((i for i in range(created+1,len(parent)) if (m := CLOSE.fullmatch(parent[i])) and int(m[1])==fd),None)
    if close is None or close <= start:
        raise ValueError("invalid receipt timer lifetime")
    def arms(trace):
        result = []
        for row in trace:
            if row.startswith(f"timerfd_settime({fd},"):
                m = SET.fullmatch(row)
                if m is None:
                    raise ValueError("invalid absolute receipt timer arm")
                result.append(int(m[2])*10**9 + int(m[3]))
        return result
    deadline = stage["receipt_wait_deadline_ns"]
    visible = stage["receipt_observed_ns"] + delay_ns
    setup = arms(parent[created+1:start])
    receiver = rows(reader["tid"])
    installed = arms(receiver)
    from replay_wake_order import stamp
    receives = [i for i,r in enumerate(receiver) if r.startswith(f"recvmsg({reader['fd']},")
                and re.search(r"\)\s+= 1$",r)]
    gates = [i for i,r in enumerate(receiver) if stamp(r)==visible]
    if (len(receives)!=1 or len(gates)!=1 or receives[0]>=gates[0]
            or arms(receiver[receives[0]+1:gates[0]])!=installed):
        raise ValueError("receipt timer installation lacks its enrolled notification and gate")
    target = max(stage["target_ns"], visible) if combined else visible
    if (target >= deadline or arms(parent[start:close]) or
            (setup,installed) not in (([deadline],[target]), ([deadline,target],[]))):
        raise ValueError("receipt timer lacks its capture and qualified visibility targets")
    thread = rows(tid)
    polls = [i for i,r in enumerate(thread) if r.startswith(f"poll([{{fd={fd},")]
    if len(polls) != 1:
        raise ValueError("expected one receipt timer poll")
    i, = polls
    if (not re.fullmatch(rf"poll\(\[\{{fd={fd}, events=POLLIN\}}, \{{fd={cancel}, events=POLLIN\}}\], 2, -1\)"
                         rf"\s+= 1 \(\[\{{fd={fd}, revents=POLLIN\}}\]\)", thread[i])
            or (not combined and not any(r.startswith(f"poll([{{fd={stage['publication_timer_fd']},") for r in thread[:i]))
            or not any(r.startswith("write(") for r in thread[i+1:])):
        raise ValueError("receipt poll did not qualify the staged write")
    if combined:
        reads = [j for j,r in enumerate(thread) if r.startswith(("read(","readv("))]
        writes = [j for j,r in enumerate(thread) if r.startswith(("write(","writev("))]
        waits = [j for j,r in enumerate(thread) if r.startswith(("poll(","ppoll(","select(","pselect6("))]
        if (len(reads)!=2 or len(writes)!=1 or not reads[-1]<i<writes[0]
                or [j for j in waits if j>reads[-1]] != [i]):
            raise ValueError("expected one combined wait between closed input and output")
