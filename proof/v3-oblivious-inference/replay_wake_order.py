"""Check the collector's successful kernel returns on the public wake grid."""
import argparse
import json
import lzma
from pathlib import Path
import re

SLEEP = re.compile(r"clock_nanosleep\(CLOCK_MONOTONIC, TIMER_ABSTIME, "
                   r"\{tv_sec=(\d+), tv_nsec=(\d+)\}, NULL\)\s+= 0")
WRITE = re.compile(r"write\((0x[0-9a-f]+), (?:0x[0-9a-f]+|BUFFER), (0x[0-9a-f]+)\)\s+= (0x[0-9a-f]+)")
CLOSE = re.compile(r"close\((\d+)\)\s+= 0")
COUNT = re.compile(r"ioctl\((\d+), FIONREAD, \[(\d+)\]\)\s+= 0")
READY = re.compile(r"poll\(\[\{fd=(\d+), events=POLLIN\}\], 1, 0\)\s+= "
                   r"(?:0 \(Timeout\)|1 \(\[\{fd=(\d+), revents=(POLLIN(?:\|POLLHUP)?|POLLHUP)\}\]\))")
RESTART = " = ? ERESTARTNOHAND (To be restarted if no handler)"
CHILD_EXIT = re.compile(r"--- SIGCHLD \{si_signo=SIGCHLD, si_code=CLD_EXITED, si_pid=\d+, si_uid=\d+, "
                        r"si_status=0, si_utime=\d+(?: /\* [0-9.]+ s \*/)?"
                        r", si_stime=\d+(?: /\* [0-9.]+ s \*/)?\} ---")
ARCHIVE = "wake-order.trace.xz"


def stamp(row):
    match = SLEEP.fullmatch(row)
    if match:
        sec, ns = map(int, match.groups())
        if ns < 1_000_000_000:
            return sec * 1_000_000_000 + ns


def restarted_stamp(row):
    if row.endswith(RESTART):
        return stamp(row[:-len(RESTART)] + " = 0")


def expected(summary):
    origin = summary["wake_clock_origin_ns"]
    if type(origin) is not int or origin < 0:
        raise ValueError("invalid observer monotonic clock origin")
    base = origin + summary["staged_output"]["armed_ns"]
    return [base + delay + tick * 250_000 for delay in (1_000_000_000, 1_400_000_000)
            for tick in range(1025)]


def extract(rows, deadlines):
    # Retain every observed syscall row in the release interval. Elide
    # buffer pointers from raw write arguments before archiving.
    kept = []
    for row in rows:
        if not kept and deadlines[0] not in (stamp(row), restarted_stamp(row)):
            continue
        kept.append(re.sub(r"(?<=, )0x[0-9a-f]+(?=, 0x)", "BUFFER", row) if WRITE.fullmatch(row) else row)
        if stamp(row) == deadlines[-1]:
            return kept
    raise ValueError("incomplete public wake trace")


def check(summary, rows):
    from replay_session import staged_bounds
    stage = summary["staged_output"]
    replay = staged_bounds(summary, stage["armed_ns"])
    if "release_word_hex" not in replay:
        raise ValueError("release-word replay required")
    deadlines = expected(summary)
    count = 0
    write = close = None
    probes = []
    read_fd = None
    interrupted = 0
    pending = False
    for row in rows:
        retry = restarted_stamp(row)
        if retry is not None:
            if count >= len(deadlines) or retry != deadlines[count]:
                raise ValueError("interrupted sleep on different deadline")
            interrupted += 1
            pending = True
            continue
        if "clock_probes" in summary and CHILD_EXIT.fullmatch(row):
            continue
        at = stamp(row)
        if at is not None:
            if count >= len(deadlines) or at != deadlines[count]:
                raise ValueError("different absolute wake order")
            count += 1
            pending = False
        elif pending:
            raise ValueError("release operation before interrupted sleep completed")
        elif match := WRITE.fullmatch(row):
            fd, demand, sent = (int(token, 16) for token in match.groups())
            if write is not None or not 0 < demand == sent == replay["answer_bytes"]:
                raise ValueError("different bounded write")
            write = count, fd
        elif match := CLOSE.fullmatch(row):
            if close is not None:
                raise ValueError("additional close inside release grid")
            close = count, int(match.group(1))
        elif "wake_probes" in summary and (match := COUNT.fullmatch(row)):
            fd, value = map(int, match.groups())
            probes.append((count, "count", value, write is not None, close is not None))
            if read_fd is not None and read_fd != fd:
                raise ValueError("probe descriptor changed")
            read_fd = fd
        elif "wake_probes" in summary and (match := READY.fullmatch(row)):
            fd, returned, flags = match.groups()
            if read_fd != int(fd) or (returned is not None and fd != returned):
                raise ValueError("readiness sample on different descriptor")
            value = {None: 0, "POLLIN": 1, "POLLHUP": 16, "POLLIN|POLLHUP": 17}[flags]
            probes.append((count, "ready", value, write is not None, close is not None))
        else:
            raise ValueError("unrecognized or incomplete kernel return inside release grid")
    slots = replay["target_randomness"]
    if (count != len(deadlines) or write is None or close is None or write[1] != close[1]
            or write[0] != slots["write_ticket"] + 1 or close[0] != slots["close_ticket"] + 1026):
        raise ValueError("write or close outside selected wake interval")
    result = {"interrupted_wakes": interrupted} if interrupted else {}
    if "wake_probes" in summary:
        size = replay["answer_bytes"]
        first = size if write[0] < 512 else 0
        adaptive = [(512, "count", first)]
        if first:
            adaptive.append((1538, "ready", 17 if close[0] < 1538 else 1))
        else:
            adaptive.append((768, "count", size if write[0] < 768 else 0))
        expected_probes = [(g, cmd, v, write[0] < g, close[0] < g) for g, cmd, v in adaptive]
        expected_probes += [(write[0], "count", size, True, False), (write[0], "ready", 1, True, False),
                            (close[0], "count", size, True, True), (close[0], "ready", 17, True, True)]
        # Stable ordering keeps the policy's query before the writer's
        # inspection when both fall at the same wake.
        expected_probes.sort(key=lambda item: item[0])
        if (probes != expected_probes or read_fd == write[1]
                or [list(item) for item in adaptive] != summary["wake_probes"]):
            raise ValueError("different adaptive recipient observations")
        result["adaptive_probes"] = summary["wake_probes"]
        result["reader_descriptor"] = read_fd
    return dict(**result, successful_wakes=count, write_after_wake=write[0], close_after_wake=close[0],
                collector_descriptor=write[1], transferred_bytes=replay["answer_bytes"])


def replay(archive):
    summary = json.loads((archive / "summary.json").read_bytes())
    with lzma.open(archive / ARCHIVE, "rt") as trace:
        return check(summary, trace.read().splitlines())


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("archive", type=Path)
    cli.add_argument("--extract", type=Path)
    args = cli.parse_args()
    if args.extract:
        report = json.loads((args.archive / "summary.json").read_bytes())
        lines = extract(args.extract.read_text().splitlines(), expected(report))
        check(report, lines)
        with lzma.open(args.archive / ARCHIVE, "xt") as output:
            output.write("\n".join(lines) + "\n")
    print(json.dumps(replay(args.archive), indent=2))
