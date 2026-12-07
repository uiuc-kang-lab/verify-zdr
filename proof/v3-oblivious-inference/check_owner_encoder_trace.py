"""Check private record and request transfer widths in a captured uniform-decode cover."""
import argparse
import json
from pathlib import Path
import re

from canonical_candidate_profile import FIXED_READER_RECIPIENT, UNIFORM_DECODE_PROFILES, supervised_evidence
from canonical_candidate_replay import owner_receives


def fixed_file_reads(rows, port, *, pipe_writer=None, traced_ioctl=False):
    # The successful recvmsg supplied a pidfd. The owner closes it before
    # opening the file, reading the single record and closing its descriptor.
    if traced_ioctl:
        # v8 includes ioctl for recipient occupancy sampling. The owner's
        # Python file objects also query the terminal type when opened.
        if len(rows)!=8 or pipe_writer is None:
            raise ValueError("missing fixed owner descriptor probes")
        body=re.match(r"read\((0x[0-9a-f]+),",rows[2])
        pipe=re.fullmatch(rf"pipe2\(\[(\d+), {pipe_writer}\], O_CLOEXEC\)\s+= 0",rows[5])
        if not body or not pipe:
            raise ValueError("different fixed owner descriptor probe targets")
        for i,fd in ((1,int(body[1],16)),(6,pipe_writer),(7,int(pipe[1]))):
            if not re.fullmatch(rf"ioctl\({fd}, TCGETS, 0x[0-9a-f]+\)\s+= -1 ENOTTY \(Inappropriate ioctl for device\)",rows[i]):
                raise ValueError("unexpected fixed owner terminal probe")
        rows=[rows[i] for i in (0,2,3,4,5)]
    if pipe_writer is not None:
        created = re.fullmatch(rf"pipe2\(\[(\d+), {pipe_writer}\], O_CLOEXEC\)\s+= 0", rows[-1]) if rows else None
        if created is None or int(created[1]) <= 2 or int(created[1]) in (port, pipe_writer):
            raise ValueError("record handoff pipe does not match the encoder write")
        rows = rows[:-1]
    if len(rows) != 4 or not re.fullmatch(r"close\(\d+\)\s+= 0", rows[0]):
        raise ValueError("unexpected calls before the fixed record handoff")
    first = re.fullmatch(r"read\((0x[0-9a-f]+), (0x[0-9a-f]+), 0x1000\)\s+= 0x41", rows[1])
    if first is None:
        raise ValueError("missing fixed file read")
    fd, address = (int(field,16) for field in first.groups())
    if (fd <= 2 or fd == port
            or not re.fullmatch(rf"read\({fd:#x}, {address + 65:#x}, 0xfbf\)\s+= 0", rows[2])
            or not re.fullmatch(rf"close\({fd}\)\s+= 0", rows[3])):
        raise ValueError("fixed file lacks matching EOF and close")


def fixed_response_reads(rows, port, width=1052):
    """Check the single-write encoder's pipe from creation through reader close."""
    body = re.compile(rf"read\((0x[0-9a-f]+), (0x[0-9a-f]+), {width+1:#x}\)\s+= {width:#x}")
    matches = [(i,m) for i,row in enumerate(rows) if (m := body.fullmatch(row))]
    if len(matches) != 1:
        raise ValueError("missing unique fixed-buffer encoder response")
    index, found = matches[0]
    fd, address = (int(x,16) for x in found.groups())
    created = [i for i,row in enumerate(rows[:index])
               if re.fullmatch(rf"pipe2\(\[{fd}, \d+\], O_CLOEXEC\)\s+= 0",row)]
    if fd <= 2 or fd == port or not created:
        raise ValueError("missing owner encoder response pipe")
    close = next((i for i in range(created[-1]+1,len(rows))
                  if re.fullmatch(rf"close\({fd}\)\s+= 0",rows[i])),None)
    if close is None or close <= index:
        raise ValueError("invalid encoder response descriptor lifetime")
    calls = [row for row in rows[created[-1]+1:close]
             if row.startswith((f"read({fd:#x},",f"readv({fd:#x},"))]
    cursor = 0
    complete = False
    for row in calls:
        call = re.fullmatch(rf"read\({fd:#x}, {address+cursor:#x}, {width+1-cursor:#x}\)\s+= (.*)",row)
        if complete or call is None:
            raise ValueError("different encoder response buffer or demand")
        result = call[1]
        if result.startswith(("-1 EINTR ","? ERESTARTSYS ")):
            continue
        if cursor == 0 and result == hex(width):
            cursor = width
        elif cursor == width and result == "0":
            complete = True
        else:
            raise ValueError("different encoder response width")
    if not complete:
        raise ValueError("missing encoder EOF probe")


def sibling_encoder_exit(capture, supervisor_pid, owner_tid, width=1052):
    # SIGCHLD is process-directed. Linux can deliver the child's exit
    # signal to a sibling of the owner even if the owner reaps the child.
    supervisor = (capture / f"checkpoint.timer.{supervisor_pid}").read_text().splitlines()
    siblings = {int(m[1]) for row in supervisor
                if "CLONE_THREAD" in row and (m := re.fullmatch(r"clone(?:3)?\(.*\)\s+= (\d+)", row))}
    if owner_tid not in siblings:
        raise ValueError("missing supervisor owner thread")
    candidates = []
    for tid in (siblings | {supervisor_pid}) - {owner_tid}:
        for row in (capture / f"checkpoint.timer.{tid}").read_text().splitlines():
            signal = re.fullmatch(r"--- SIGCHLD \{.*si_code=CLD_EXITED, si_pid=(\d+), .*si_status=0, .*\} ---", row)
            if signal:
                child_trace = (capture / f"checkpoint.timer.{signal[1]}").read_text()
                if (re.search(rf"^write\(0x1, 0x[0-9a-f]+, {width:#x}\)\s+= {width:#x}$", child_trace, re.M)
                        and re.search(r"^read\(0, 0x[0-9a-f]+, 0x2000\)\s+= 0x41$", child_trace, re.M)):
                    candidates.append(row)
    if len(candidates) != 1:
        raise ValueError("ambiguous encoder child exit")
    return candidates[0]


def check(capture):
    def load(name):
        return json.loads((capture / "session" / f"{name}.json").read_bytes())

    owner = load("candidate-owner")
    reader = load("notification-reader")
    ticket = load("local-ticket")
    if owner["profile"] not in UNIFORM_DECODE_PROFILES:
        raise ValueError("different owner profile")
    reference = supervised_evidence(owner["profile"])["reference"]["sha256"]
    fast = "admission_helper_sha256" in owner
    width = 1 if fast else 1052
    if fast:
        from candidate_owner_handoff import ADMISSION_SHA256
        if (owner["admission_helper_sha256"] != ADMISSION_SHA256 or "input_encoder_sha256" in owner
                or "encoder_read_buffer" in owner or "admission_fd" not in owner):
            raise ValueError("different admission helper")
    elif owner["input_encoder_sha256"] != reference:
        raise ValueError("different owner encoder")
    if owner["input_record_bytes"] != 65:
        raise ValueError("different owner record width")
    owner_receives(capture, owner, reader, ticket["local_receipt"])
    rows = (capture / f"checkpoint.timer.{owner['owner_tid']}").read_text().splitlines()
    port = owner["port_fd"]
    query, = [i for i,line in enumerate(rows) if line.startswith(f"recvmsg({port},") and 'iov_base="P"' in line]
    decision = next((i for i in range(query + 1, len(rows)) if rows[i].startswith("sendto(")), None)
    if decision is None or not re.fullmatch(rf"sendto\({port:#x}, 0x[0-9a-f]+, 0x1, 0, 0, 0\)\s+= 0x1", rows[decision]):
        raise ValueError("missing owner admission reply")
    middle = rows[query+1:decision]
    if "presealed_reference_fd" in owner and any("F_ADD_SEALS" in row for row in middle):
        raise ValueError("owner sealed another image during admission")
    writes = [(i,line) for i,line in enumerate(middle) if line.startswith(("write(", "writev(", "sendmsg(", "sendmmsg("))]
    if len(writes) != 1:
        raise ValueError("unexpected owner writes before decision")
    written, line = writes[0]
    supplied = re.fullmatch(r"write\((0x[0-9a-f]+), 0x[0-9a-f]+, 0x41\)\s+= 0x41", line)
    if not supplied or int(supplied[1], 16) <= 2 or int(supplied[1],16) == port:
        raise ValueError("owner did not supply one 65-byte private record")
    fd = int(supplied[1],16)
    if written+1 >= len(middle) or not re.fullmatch(rf"close\({fd}\)\s+= 0",middle[written+1]):
        raise ValueError("owner did not close the completed record pipe")
    deaths = [(i,line) for i,line in enumerate(middle) if line.startswith("--- SIGCHLD")]
    if deaths:
        if len(deaths) != 1 or deaths[0][0] <= written:
            raise ValueError("unexpected encoder child exit order")
        exited, signal = deaths[0]
        reads_start = exited + 1
    else:
        signal = sibling_encoder_exit(capture,reader["pid"],owner["owner_tid"],width)
        # The traces have no common clock. Within the owner thread the
        # last two reads collect the encoder body and EOF before admission.
        reads_start = written + 1
    child = re.fullmatch(r"--- SIGCHLD \{si_signo=SIGCHLD, si_code=CLD_EXITED, si_pid=(\d+), si_uid=\d+, si_status=0, .*\} ---", signal)
    if not child or int(child[1]) in (reader["pid"], owner["pid"], owner["owner_tid"]):
        raise ValueError("wrong encoder child exit")
    fixed = owner.get("encoder_read_buffer")
    if fast:
        fixed_response_reads(middle[written+1:],port,width)
    elif fixed is not None:
        if fixed != "fixed-1053-v1":
            raise ValueError("unknown owner encoder read buffer")
        fixed_response_reads(middle[written+1:],port)
    else:
        returned = [r for r in middle[reads_start:] if r.startswith("read(")]
        if not deaths:
            matches = [i for i,r in enumerate(returned) if re.search(r"\s= 0x41c$", r)]
            if matches != [len(returned)-2]:
                raise ValueError("ambiguous owner response body")
            returned = returned[-2:]
        if len(returned) != 2:
            raise ValueError("unexpected owner response reads")
        body = re.fullmatch(r"read\((0x[0-9a-f]+), 0x[0-9a-f]+, 0x1000\)\s+= 0x41c", returned[0])
        if not body or int(body[1],16) <= 2 or int(body[1],16) == port or not re.fullmatch(rf"read\({re.escape(body[1])}, 0x[0-9a-f]+, 0xbe4\)\s+= 0", returned[1]):
            raise ValueError("owner did not receive 1052 bytes followed by EOF")
    child_rows = (capture / f"checkpoint.timer.{child[1]}").read_text().splitlines()
    transfers = [line for line in child_rows if line.startswith(("read(0,", "write(", "writev(", "sendto(", "sendmsg(", "sendmmsg("))]
    # The pinned Rust stdin lock requests its full buffer, then returns the
    # available 65 bytes. The generated helper writes its full request once.
    expected = [r"read\(0, 0x[0-9a-f]+, 0x2000\)\s+= 0x41"]
    if fast:
        expected.append(r"read\(0, 0x[0-9a-f]+, 0x2000\)\s+= 0")
    expected.append(rf"write\(0x1, 0x[0-9a-f]+, {width:#x}\)\s+= {width:#x}")
    if (len(transfers) != len(expected) or any(not re.fullmatch(pattern,row) for pattern,row in zip(expected,transfers))
            or child_rows[-len(expected)-1:-1] != transfers or not re.fullmatch(r"exit_group\(0\)\s+= \?",child_rows[-1])):
        raise ValueError("different encoder stdin, stdout or exit")
    framing = {}
    if owner.get("input_format") == "fixed-record-v1":
        supervisor = (capture / f"checkpoint.timer.{reader['pid']}").read_text()
        pipe_traced = any(row.startswith("pipe2(") for row in supervisor.splitlines())
        fixed_file_reads(middle[:written], port, pipe_writer=fd if pipe_traced else None,
                         traced_ioctl=owner["profile"]==FIXED_READER_RECIPIENT)
        framing["file_read_returns"] = [65, 0]
    identity = dict(admission_helper_sha256=ADMISSION_SHA256, decision_bytes=1) if fast else dict(encoder_sha256=reference, request_bytes=1052)
    return dict(**framing, **identity, owner_tid=owner["owner_tid"], encoder_pid=int(child[1]),
                record_bytes=65, admitted=owner["prompt_accepted"])


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("capture",type=Path)
    print(json.dumps(check(cli.parse_args().capture),indent=2))
