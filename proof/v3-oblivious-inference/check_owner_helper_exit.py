"""Check completed cover helper exits against the two addressed writer close calls.

The pinned supervisor samples the admission reply after process.wait(), and
prepared_ns after subprocess.run(check=True). The strace filter omits wait,
execve, dup2 and close_range. The timestamp bounds rely on those supervisor
call sites. They bound references in these two child fd tables only.
"""
import json
import re

from check_owner_encoder_trace import check as check_admission
from dispatcher_trace import CLONE
from mailbox_placement import CHECKPOINT_BYTES


def one(items, label):
    if len(items) != 1:
        raise ValueError(f"expected one {label}")
    return items[0]


def check(capture, admission=None):
    def load(name):
        return json.loads((capture/"session"/(name+".json")).read_bytes())

    summary, owner, reference = load("summary"), load("candidate-owner"), load("addressed-reference")
    admission = check_admission(capture) if admission is None else admission
    if (reference.get("reference_images") != {"executable": "sealed-memfd", "checkpoint": "immutable-fd"}
            or "admission_helper_sha256" not in admission):
        raise ValueError("expected presealed preparation and single-byte admission")
    traces = {int(f.suffix[1:]): f.read_text().splitlines() for f in capture.glob("checkpoint.timer.*")}
    parent = load("notification-reader")["pid"]
    # Walk the complete shared supervisor table lineage. Each non-thread
    # helper must have a unique birth in its enrolled launching thread.
    threads = {parent}
    pending = [parent]
    while pending:
        for line in traces[pending.pop()]:
            if m := CLONE.fullmatch(line):
                tid = int(m[1])
                if "CLONE_FILES" not in line or tid in threads or tid not in traces:
                    raise ValueError("invalid supervisor thread lineage")
                threads.add(tid)
                pending.append(tid)

    def fork(tid):
        births = [int(m[1]) for line in traces[tid]
                  if (m := re.fullmatch(r"vfork\(\)\s+= (\d+)", line))]
        return one(births, "helper fork")

    adm_tid = owner["owner_tid"]
    if adm_tid not in threads or fork(adm_tid) != admission["encoder_pid"]:
        raise ValueError("different admission child")
    image_fd = owner["presealed_reference_fd"]
    dups = [(tid, i, int(m[1])) for tid in threads for i, line in enumerate(traces[tid])
            if (m := re.fullmatch(rf"fcntl\({image_fd}, F_DUPFD_CLOEXEC, 0\)\s+= (\d+)", line))]
    wake_tid, i, code = one(dups, "preparation executable duplication")
    producers = [int(m[1]) for line in traces[wake_tid][i+1:] if (m := CLONE.fullmatch(line))]
    prep_tid = one(producers, "preparation worker")
    prep_pid = fork(prep_tid)
    prep_rows = traces[prep_tid]
    birth = next(i for i,line in enumerate(prep_rows) if line.startswith("vfork("))
    seals = r"F_SEAL_SEAL\|F_SEAL_SHRINK\|F_SEAL_GROW\|F_SEAL_WRITE"
    weights = one([int(m[1]) for line in prep_rows[:birth] if (m := re.fullmatch(
        rf"fcntl\((\d+), F_GET_SEALS\)\s+= 0xf \(seals {seals}\)", line))], "sealed checkpoint")
    helper_pids = (admission["encoder_pid"], prep_pid)
    if len(set(helper_pids)) != 2 or any(pid in threads or pid not in traces for pid in helper_pids):
        raise ValueError("ambiguous helper identity")
    for pid, inherited, width in ((helper_pids[0], [owner["admission_fd"]], 1), (prep_pid, [code, weights], 16)):
        child = [line for line in traces[pid] if not line.startswith("--- ")]
        if (any(fd < 3 for fd in inherited) or len(set(inherited)) != len(inherited)
                or len(child) < 2*len(inherited)+2):
            raise ValueError("invalid inherited helper descriptors")
        for index, fd in enumerate(sorted(inherited)):
            if (not re.fullmatch(rf"fcntl\({fd}, F_GETFD\)\s+= 0x1 \(flags FD_CLOEXEC\)",child[2*index])
                    or not re.fullmatch(rf"fcntl\({fd}, F_SETFD, 0\)\s+= 0",child[2*index+1])):
                raise ValueError("missing inherited sealed descriptor")
        transfers = [line for line in child if line.startswith((
            "write(", "writev(", "sendto(", "sendmsg(", "sendmmsg(", "recvmsg(",
            "fork(", "vfork(", "clone(", "clone3("))]
        if (transfers != child[-2:-1]
                or not re.fullmatch(rf"write\(0x1, 0x[0-9a-f]+, {width:#x}\)\s+= {width:#x}", child[-2])
                or not re.fullmatch(r"exit_group\(0\)\s+= \?", child[-1])):
            raise ValueError("unexpected helper output, process birth or exit")
        if pid == prep_pid:
            data = [line for line in child if re.fullmatch(
                rf"read\(0x[0-9a-f]+, 0x[0-9a-f]+, {CHECKPOINT_BYTES:#x}\)\s+= {CHECKPOINT_BYTES:#x}", line)]
            one(data, "complete preparation checkpoint read")
        signal = rf"--- SIGCHLD \{{si_signo=SIGCHLD, si_code=CLD_EXITED, si_pid={pid}, si_uid=\d+, si_status=0, .*\}} ---"
        one([line for tid in threads for line in traces[tid] if re.fullmatch(signal,line)], "successful helper death signal")

    admission_end = owner["prompt_reply_start_ns"]
    prepare_end = reference["events"]["prepared_ns"]
    stage = summary["staged_publication"]["writer_close_begin_ns"]
    guard = summary["writer_retirement"]["begin_ns"]
    if (any(type(n) is not int or n<=0 for n in (admission_end,prepare_end,stage,guard))
            or not owner["prompt_query_ns"] <= admission_end <= owner["prompt_decision_ns"]
            or reference["events"]["request_forwarded_ns"] > prepare_end):
        raise ValueError("invalid trusted helper completion samples")
    # A negative margin leaves the order unproved. It is never evidence of
    # a live helper at the close. Zero permits a tie at clock resolution.
    last_upper = max(admission_end, prepare_end)
    return dict(admission_pid=helper_pids[0], preparation_pid=prep_pid,
                admission_exit_upper_ns=admission_end, preparation_exit_upper_ns=prepare_end,
                stage_close_minus_last_exit_upper_ns=stage-last_upper,
                guard_close_minus_last_exit_upper_ns=guard-last_upper)
