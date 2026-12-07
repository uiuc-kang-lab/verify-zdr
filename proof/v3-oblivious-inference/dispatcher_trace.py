"""Replay the public dispatcher's own timer, thread and sole notification syscall."""
import json
import re
import threading
import time
from prearmed_trace import CREATE, SET, READ, CLOSE
from replay_wake_order import stamp

from checkpoint_observer import DISPATCH_DELAY_NS as DELAY
CLONE=re.compile(r"clone(?:3)?\(.*CLONE_THREAD.*\)\s+= (\d+)")


def children(rows):
    return [int(m[1]) for line in rows if (m:=CLONE.fullmatch(line))]


# strace -ff writes this much of an absolute sleep before waiting for its
# return. The pending prefix alone makes no claim about kernel return time.
_SLEEP_ENTRY = re.compile(r"clock_nanosleep\(CLOCK_MONOTONIC, TIMER_ABSTIME, "
                         r"\{tv_sec=(\d+), tv_nsec=(\d+)\}, ")

def release_observations(rows, seen, observations):
    for i,row in enumerate(rows):
        issued = _SLEEP_ENTRY.match(row)
        if issued is None:
            continue
        sec,ns = map(int,issued.groups())
        if ns >= 1_000_000_000:
            continue
        target = sec*1_000_000_000+ns
        if "entry" not in observations:
            observations["entry"] = dict(line=i, length=issued.end(), target_ns=target, seen_ns=seen)
        if stamp(row) is not None:
            if "return" not in observations:
                observations["return"] = dict(line=i, length=len(row), target_ns=target, seen_ns=seen)
            return


def check_release_observations(raw, observations, target, timer_seen):
    from replay_wake_order import restarted_stamp
    if not isinstance(observations,dict) or set(observations)!={"entry","return"}:
        raise ValueError("incomplete live request release samples")
    indices = [i for i,row in enumerate(raw) if row.startswith("clock_nanosleep(")]
    if (not indices or stamp(raw[indices[-1]])!=target
            or any(restarted_stamp(raw[i])!=target for i in indices[:-1])):
        raise ValueError("different sampled request release or retry")
    stamps = {}
    for key in ("entry","return"):
        sample = observations[key]
        if (not isinstance(sample,dict) or set(sample)!={"line","length","target_ns","seen_ns"}
                or any(type(x) is not int for x in sample.values())):
            raise ValueError("invalid request release sample")
        index = sample["line"]
        if (sample["target_ns"]!=target or index!=(indices[0] if key=="entry" else indices[-1])
                or (key=="entry" and sample["length"]!=_SLEEP_ENTRY.match(raw[index]).end())
                or (key=="return" and sample["length"]!=len(raw[index]))):
            raise ValueError("sampled release prefix differs from enrolled client trace")
        stamps[key] = sample["seen_ns"]
    if not (target-1_000_000_000<=stamps["entry"]<=stamps["return"]<=timer_seen
            and target<=stamps["return"]):
        raise ValueError("inconsistent live request release clock samples")
    return stamps


def decision_observations(rows, seen, observations):
    # The enrolled cover writes P, then reads a single decision byte. The
    # completed exchange and descriptor lifetime are checked during replay.
    for i,row in enumerate(rows):
        if row.startswith("clock_nanosleep("):
            return
        cue = re.fullmatch(r"write\((0x[0-9a-f]+), 0x[0-9a-f]+, 0x1\)\s+= 0x1",row)
        if cue is None:
            continue
        read = re.compile(rf"read\({cue[1]}, (0x[0-9a-f]+), 0x1(?![0-9a-f])")
        for j in range(i+1,len(rows)):
            line = rows[j]
            if line.startswith("--- SIG"):
                continue
            issued = read.match(line)
            if issued is None:
                return
            identity = dict(fd=int(cue[1],16),address=int(issued[1],16))
            if "entry" not in observations:
                observations["entry"] = dict(line=j,length=issued.end(),seen_ns=seen,**identity)
            if re.fullmatch(read.pattern+r"\)\s+= 0x1",line):
                observations["return"] = dict(line=j,length=len(line),seen_ns=seen,**identity)
                return
        return


def check_decision_observations(raw, observations, auth, release):
    expected = {}
    decision_observations(raw,0,expected)
    if set(expected)!={"entry","return"} or not isinstance(observations,dict) or set(observations)!=set(expected):
        raise ValueError("incomplete owner decision read samples")
    stamps = {}
    for key,spec in expected.items():
        sample = observations[key]
        if (not isinstance(sample,dict) or set(sample)!=set(spec) or any(type(x) is not int for x in sample.values())
                or any(sample[k]!=spec[k] for k in ("line","length","fd","address"))):
            raise ValueError("owner decision sample differs from client read")
        stamps[key] = sample["seen_ns"]
    if not auth<=stamps["entry"]<=stamps["return"]<=release:
        raise ValueError("owner decision sample clocks out of order")
    return stamps


def entry_watcher(pid,session,deadline,*,sample_request_release=False,sample_owner_decision=False):
    def watch():
        parent=session.parent/f"checkpoint.timer.{pid}"
        observations = {}
        decision = {}
        while time.monotonic_ns()<deadline:
            rows=parent.read_text().splitlines() if parent.exists() else []
            if sample_request_release and "return" not in observations:
                seen = time.monotonic_ns()
                if sample_owner_decision and "return" not in decision:
                    decision_observations(rows,seen,decision)
                release_observations(rows,seen,observations)
            tids=children(rows)
            timers=[int(m[1]) for line in rows if (m:=CREATE.fullmatch(line))]
            if len(tids)==len(timers)==2:
                dispatch=session.parent/f"checkpoint.timer.{tids[1]}"
                calls=dispatch.read_text().splitlines() if dispatch.exists() else []
                def pending(rows,fd):
                    return rows and re.fullmatch(rf"read\({fd:#x}, 0x[0-9a-f]+, 0x8",rows[-1])
                if pending(calls,timers[0]) and pending(rows,timers[1]):
                    seen=time.monotonic_ns()
                    for name,thread,fd in (("dispatcher",tids[1],timers[0]),("timer",pid,timers[1])):
                        event=dict(client_pid=thread,timer_fd=fd,seen_ns=seen)
                        if sample_request_release and name=="timer":
                            event["request_release_samples"] = observations
                            if sample_owner_decision:
                                event["owner_decision_read_samples"] = decision
                        (session/f"{name}-entry.json").write_text(json.dumps(event,indent=2)+"\n")
                    return
            time.sleep(.005)
    t=threading.Thread(target=watch,daemon=True)
    t.start()
    return t


def archive(session,pid):
    parent=session.parent/f"checkpoint.timer.{pid}"
    worker,dispatcher=children(parent.read_text().splitlines())
    calls=(session.parent/f"checkpoint.timer.{dispatcher}").read_text().splitlines()
    safe=[re.sub(r"^((?:read|sendto)\(0x[0-9a-f]+, )0x[0-9a-f]+",r"\1BUF",row) for row in calls]
    (session/"dispatcher.trace").write_text("\n".join(safe)+"\n")
    return worker


def check(session,report,*,candidate_role=None,candidate_cue=None,candidate_profile=None,traced_owner_dup=False):
    from development_profiles import DISPATCH_COVER,DISPATCH_REAL
    if candidate_role is not None:
        from canonical_candidate_profile import candidate
        if report["client_sha256"] != candidate(candidate_profile).client or candidate_role not in ("cover","genuine"):
            raise ValueError("different candidate dispatcher")
    cover = candidate_role == "cover" or report["client_sha256"] == DISPATCH_COVER
    genuine = candidate_role == "genuine" or report["client_sha256"] == DISPATCH_REAL
    rows=(session/"prearmed.trace").read_text().splitlines()
    start=stamp(rows.pop(0))
    direct = report["readiness"].get("joined_handoff") == "direct-slot-v1"
    if direct and (not rows or not re.fullmatch(rf"exit_group\({report['client_exit']}\)\s+= \?",rows.pop())):
        raise ValueError("different enrolled client termination")
    cut=report["readiness"]["deadline_ns"]
    observed=report["readiness"]["observed_ns"]
    target=cut+DELAY
    missed=observed is None
    if start is None or not start<cut<target or (not missed and observed<target):
        raise ValueError("different dispatcher clock or premature publication")
    def timer(at):
        create=CREATE.fullmatch(rows.pop(0))
        arm=SET.fullmatch(rows.pop(0))
        if not create or not arm or create[1]!=arm[1] or int(arm[3])>=10**9 or int(arm[2])*10**9+int(arm[3])!=at:
            raise ValueError("wrong prearmed public timer")
        return int(create[1])
    fd=timer(target)
    gate=timer(cut)
    from canonical_candidate_profile import FIXED_READER_RECIPIENT
    traced_masks=candidate_profile==FIXED_READER_RECIPIENT
    def mask(args):
        if not rows or not re.fullmatch(r"rt_sigprocmask\("+re.escape(args)+r"\)\s+= 0",rows.pop(0)):
            raise ValueError("different signal mask around dispatcher thread creation")
    if traced_masks:
        mask("SIG_UNBLOCK, [RTMIN RT_1], NULL, 8")
    def thread():
        if traced_masks:
            mask("SIG_BLOCK, ~[], [], 8")
        if rows[0].startswith("clone3(") and rows[0].endswith("= -1 ENOSYS (Function not implemented)"):
            rows.pop(0)
        m=CLONE.fullmatch(rows.pop(0))
        if not m:
            raise ValueError("missing enrolled thread")
        if traced_masks:
            mask("SIG_SETMASK, [], NULL, 8")
        return int(m[1])
    worker=thread()
    dispatcher=thread()
    def expired(lines,timer_fd):
        m=READ.fullmatch(lines.pop(0))
        if not m or tuple(int(x,16) for x in m.groups())!=(timer_fd,8,8):
            raise ValueError("expected one timer expiration")
    expired(rows,gate)
    calls=(session/"dispatcher.trace").read_text().splitlines()
    if traced_masks:
        from cover_transport import worker_body
        calls=worker_body(calls)
    if direct and (not calls or not re.fullmatch(r"exit\(0\)\s+= \?",calls.pop())):
        raise ValueError("different enrolled dispatcher termination")
    expired(calls,fd)
    status=r"-1 EAGAIN \(Resource temporarily unavailable\)" if missed else r"0x1"
    send=re.fullmatch(r"sendto\((0x[0-9a-f]+), BUF, 0x1, 0x4040, 0, 0\)\s+= "+status,calls.pop(0))
    if not send or len(calls)!=1 or not CLOSE.fullmatch(calls[0]) or int(CLOSE.fullmatch(calls[0])[1])!=fd:
        raise ValueError("different dispatcher send, retry or cleanup")
    public=int(send[1],16)
    pid=report["checkpoint_client_pid"]
    if len({fd,gate,public})!=3 or min(fd,gate,public)<=2 or len({worker,dispatcher,pid})!=3:
        raise ValueError("ambiguous sender or timer identity")
    result=dict(worker_tid=worker,dispatcher_tid=dispatcher,public_fd=public,timer_fd=fd,cutoff_timer_fd=gate,
                target_ns=target,offset_ns=DELAY,received_after_target_ns=None if missed else observed-target)
    pressure=session/"dispatcher-full.json"
    if pressure.is_file()!=missed:
        raise ValueError("missing or spurious full-queue evidence")
    if missed:
        evidence=json.loads(pressure.read_bytes())
        if (evidence["client_pid"]!=pid or type(evidence["fillers"]) is not int or evidence["fillers"]<=0
                or type(evidence["drained_at_ns"]) is not int or evidence["drained_at_ns"]<target):
            raise ValueError("inconsistent terminal dispatcher drain")
        result["queue_miss"]=evidence
    if candidate_role is not None and report["client_exit"] == 1:
        # main prints its fixed failure diagnostic on stderr after cleanup.
        remaining = len(b"nitro-client: request failed\n")
        start = next((i for i,row in enumerate(rows) if row.startswith("write(0x2,")),len(rows))
        for line in rows[start:]:
            call = re.fullmatch(r"write\(0x2, BUF, (0x[0-9a-f]+)\)\s+= (0x[0-9a-f]+)",line)
            if not call or int(call[1],16) != remaining or not 0 < int(call[2],16) <= remaining:
                raise ValueError("different failed candidate diagnostic")
            remaining -= int(call[2],16)
        if remaining:
            raise ValueError("missing candidate failure diagnostic")
        rows = rows[:start]
    elif candidate_role is not None and any(row.startswith("write(0x2,") for row in rows):
        raise ValueError("unexpected candidate diagnostic after positive receipt")
    if cover:
        from cover_transport import check_local_ticket
        rows=check_local_ticket(session,report,result,rows,candidate_cue=candidate_cue,traced_owner_dup=traced_owner_dup)
    if genuine and ("eof_retirement" in report or direct):
        # The EOF profile traces write on all threads, including the genuine
        # coordinator's ordinary private output after the public handles close.
        from canonical_candidate_profile import DIRECT_FRAME_PROFILES, FRAMED_PROFILES
        framed = candidate_profile in FRAMED_PROFILES
        size = 17 if framed else len(report["answer"].encode())
        if size:
            if (not framed and not report["readiness"]["bit"]) or report["client_exit"]!=0:
                raise ValueError("unexpected private output after a miss")
            first=next((i for i,row in enumerate(rows) if row.startswith("write(")),len(rows))
            if first>=len(rows)-1:
                raise ValueError("missing traced genuine output")
            cleanup=rows[:first]
            last=CLOSE.fullmatch(rows[-1])
            if last is None:
                raise ValueError("missing genuine output descriptor close")
            output_fd=int(last[1])
            if output_fd<=2 or output_fd in (gate,public):
                raise ValueError("ambiguous genuine output descriptor")
            if traced_owner_dup and not framed and (not cleanup or not re.fullmatch(
                    rf"fcntl\(1, F_DUPFD_CLOEXEC, 3\)\s+= {output_fd}", cleanup.pop())):
                raise ValueError("private output did not use the traced stdout duplicate")
            left=size
            for row in rows[first:-1]:
                if (candidate_profile in DIRECT_FRAME_PROFILES and left and
                        re.fullmatch(rf"write\({output_fd:#x}, BUF, {left:#x}\)\s+= -1 EINTR \(Interrupted system call\)",row)):
                    continue
                write=re.fullmatch(rf"write\({output_fd:#x}, BUF, (0x[0-9a-f]+)\)\s+= (0x[0-9a-f]+)",row)
                if not write or int(write[1],16)!=left or not 0<int(write[2],16)<=left:
                    raise ValueError("unexpected genuine output write")
                left-=int(write[2],16)
            if left:
                raise ValueError("incomplete genuine output writes")
            rows=cleanup
            result["traced_genuine_output_bytes"]=size
    # All sends, including unexpected second publications from the coordinator,
    # are retained by the enrolled tracer. Allow only descriptor cleanup here.
    closed=[CLOSE.fullmatch(row) for row in rows]
    if any(not m for m in closed) or any(sum(int(m[1])==v for m in closed)!=1 for v in (gate,public)):
        raise ValueError("unexpected coordinator syscall after latch")
    for name,tid,timer_fd in (("timer",pid,gate),("dispatcher",dispatcher,fd)):
        event=json.loads((session/f"{name}-entry.json").read_bytes())
        if (event["client_pid"]!=tid or event["timer_fd"]!=timer_fd or type(event["seen_ns"]) is not int
                or not start<=event["seen_ns"]<cut):
            raise ValueError("missing pre-cutoff timer wait")
        result[f"{name}_waiting_before_cutoff_ns"]=cut-event["seen_ns"]
    result["read_seen_before_cutoff_ns"]=result["timer_waiting_before_cutoff_ns"]
    return result
