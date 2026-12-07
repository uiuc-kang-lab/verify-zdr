"""Observe the pipe that connects the native client to the fixture's output collector."""
import argparse
import json
import os
from pathlib import Path
import re
import stat
import subprocess

from native_client_session import replay as replay_session, selected_client, sha
from native_write_dispatch import launch


def endpoint(proc, fd):
    path = proc / "fd" / str(fd)
    info = (proc / "fdinfo" / str(fd)).read_text()
    flags = int(re.search(r"^flags:\s+([0-7]+)$", info, re.M)[1], 8)
    if not stat.S_ISFIFO(path.stat().st_mode):
        raise ValueError("expected a pipe endpoint")
    return dict(inode=path.stat().st_ino, mode=flags & os.O_ACCMODE, fd=fd)


def observe(client, policy, port, out):
    from capture import capture, local
    pin = selected_client(client)
    rows = []

    class Peer(local.ClientPeer):
        def sendall(self, data):
            child = Path("/proc") / str(self.child.pid)
            if not (child / "exe").samefile(client) or sha(child / "exe") != pin:
                raise ValueError("different client")
            rows.append(dict(client=self.child.pid, collector=os.getpid(),
                             writer=endpoint(child, 1),
                             reader=endpoint(Path("/proc/self"), self.child.stdout.fileno())))
            super().sendall(data)

    capture(client, policy, port, out, client_sha256=pin, peer_factory=Peer,
            launcher=("strace", "-D", "-k", "-yy", "-xx", "-e", "trace=fcntl,write,close",
                      "-o", str(out / "stdout.trace")))
    checks = [[stage, pin] for stage in json.loads((out / "summary.json").read_bytes())["ownership_checks"]]
    (out / "native-process.json").write_text(json.dumps(dict(machine=os.uname().machine, checks=checks), indent=2)+"\n")
    (out / "pipe.json").write_text(json.dumps(rows, indent=2)+"\n")


def check_pipe(rows, trace, received):
    if len(rows) != 3 or any(row != rows[0] for row in rows):
        raise ValueError("pipe observations changed")
    row = rows[0]
    reader, writer = row["reader"], row["writer"]
    inode = writer["inode"]
    if (row["collector"] == row["client"] or min(row["collector"], row["client"], inode) <= 0
            or writer["fd"] != 1 or writer["mode"] != os.O_WRONLY or reader["fd"] < 0
            or reader["mode"] != os.O_RDONLY or reader["inode"] != inode):
        raise ValueError("different pipe endpoints")

    def escaped(data):
        return "".join(f"\\x{byte:02x}" for byte in data)

    pipe = "<" + escaped(f"pipe:[{inode}]".encode()) + ">"
    maps = escaped(f'/proc/{row["client"]}/maps'.encode())
    if not any(re.fullmatch(r"close\(\d+<"+re.escape(maps)+r">\) = 0", line) for line in trace):
        raise ValueError("different traced process")
    relevant = [line for line in trace if pipe in line or line.startswith("write(")]
    if len(relevant) != 3 or trace[-1] != "+++ exited with 0 +++":
        raise ValueError("unexpected stdout events")
    dup = re.fullmatch(r"fcntl\(1"+re.escape(pipe)+r", F_DUPFD_CLOEXEC, 3\) = (\d+)"+re.escape(pipe), relevant[0])
    if not dup or int(dup[1]) < 3:
        raise ValueError("different stdout duplicate")
    descriptor = dup[1]+pipe
    size = len(received)
    if relevant[1] != f'write({descriptor}, "{escaped(received)}", {size}) = {size}':
        raise ValueError("different delivered bytes")
    if relevant[2] != f"close({descriptor}) = 0":
        raise ValueError("different stdout close")
    return dict(client_pid=row["client"], collector_pid=row["collector"], pipe_inode=inode,
                writer_fd=1, duplicate_fd=int(dup[1]), reader_fd=reader["fd"], bytes_received=size)


def check_predecessors(client):
    # Ordinary returns from calls resume at the next instruction. Reject
    # computed jump targets rather than assuming they avoid the success block.
    start, end = 0x1cac90, 0x1cbab2
    listing = subprocess.check_output(["objdump", "-d", "--no-show-raw-insn",
        f"--start-address={start}", f"--stop-address={end}", client], text=True)
    instructions = [(int(pc,16), op, operands.strip()) for pc,op,operands in
        re.findall(r"^\s*([0-9a-f]+):\s+(\S+)([^\n]*)$", listing, re.M)]
    expected = {0x1cb969:0x1cb964, 0x1cb96c:0x1cb969, 0x1cba07:0x1cb96c,
                0x1cba0c:0x1cba07, 0x1cba11:0x1cba0c, 0x1cba15:0x1cba11}
    incoming = {pc:set() for pc in expected}
    if instructions[0][0] != start:
        raise ValueError("different main entry")
    for index, (pc, op, operands) in enumerate(instructions):
        targets = []
        if op.startswith(("j", "loop")):
            target = operands.split()[0]
            if not re.fullmatch("[0-9a-f]+", target):
                raise ValueError("unresolved main branch")
            targets.append(int(target,16))
        if op not in ("jmp", "ret", "ud2") and index+1 < len(instructions):
            targets.append(instructions[index+1][0])
        for target in targets:
            if target in incoming:
                incoming[target].add(pc)
    if any(incoming[target] != {pc} for target,pc in expected.items()):
        raise ValueError("different incoming completion edge")


def completion_frame(trace):
    events = []
    for line in trace:
        if line.startswith(" > "):
            if not events:
                raise ValueError("orphan unwind frame")
            events[-1][1].append(line)
        else:
            events.append((line, []))
    if len(events) < 3 or events[-1][0] != "+++ exited with 0 +++":
        raise ValueError("incomplete traced exit")
    close, frames = events[-2]
    if not re.fullmatch(r"close\(\d+<TCP:\[127\.0\.0\.1:\d+->127\.0\.0\.1:\d+\]>\) = 0", close):
        raise ValueError("missing final stream close")
    # libdw reports the call-site PC as the saved return address minus one.
    expected = (("__internal_syscall_cancel", "0x4f9937"), ("__syscall_cancel", "0x4f995c"),
                ("__libc_close", "0x52c399"), ("nitro_client::main", "0x1cba1a"))
    if len(frames) < len(expected):
        raise ValueError("missing client completion frame")
    mapped = None
    for line, (symbol, address) in zip(frames, expected):
        match = re.fullmatch(r" > (.+)\("+re.escape(symbol)+r"\+0x[0-9a-f]+\) \["+address+r"\]", line)
        if not match or (mapped is not None and match[1] != mapped):
            raise ValueError("different client completion frame")
        mapped = match[1]
    return [event for event, _ in events], "0x1cba1b"


def replay(verifier, verifier_sha, client, archive, completion=False):
    result = replay_session(verifier, verifier_sha, client, archive)
    rows = json.loads((archive / "pipe.json").read_bytes())
    trace = (archive / "stdout.trace").read_text().splitlines()
    if completion:
        check_predecessors(client)
        calls, address = completion_frame(trace)
        altered = [line.replace("[0x1cba1a]", "[0x1cb968]") for line in trace]
        try:
            completion_frame(altered)
        except ValueError as exc:
            if str(exc) != "different client completion frame":
                raise
        else:
            raise ValueError("accepted unrelated main frame")
        native = Path(__file__).with_name("native-client-output.json")
        proof = json.loads(native.read_bytes())
        if (proof["client_sha256"] != selected_client(client) or proof["completed_stream_close_return"] != address
                or proof["checker_sha256"] != sha(native.with_name("native_client_output.py"))):
            raise ValueError("different completion proof")
        result["completed_stream_close_return"] = address
        result["native_output_receipt_sha256"] = sha(native)
        trace = calls
    trace = [line for line in trace if not line.startswith(" > ")]
    answer = json.loads((archive / "summary.json").read_bytes())["answer"].encode()
    result["stdout"] = check_pipe(rows, trace, answer)
    wrong = [dict(row, reader=dict(row["reader"], inode=row["reader"]["inode"]+1)) for row in rows]
    for label, samples, data in (("different pipe endpoints", wrong, answer),
                                 ("different delivered bytes", rows, answer+b"!")):
        try:
            check_pipe(samples, trace, data)
        except ValueError as error:
            if str(error) != label:
                raise
        else:
            raise ValueError("surviving stdout control")
    result["stdout_controls"] = ["replaced reader inode", "altered collector bytes"]
    for name in ("native_stdout.py", "native_write_dispatch.py"):
        result["checker_sha256"][name] = sha(Path(__file__).with_name(name))
    return result


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cmds = cli.add_subparsers(dest="action", required=True)
    for command, fields in (("launch", ("bundle","client","out")), ("observe", ("client","policy","port","out")),
                            ("replay", ("verifier","verifier_sha","client","archive"))):
        sub = cmds.add_parser(command)
        if command == "replay":
            sub.add_argument("--completion", action="store_true")
        for field in fields:
            sub.add_argument(field, type={"port":int,"verifier_sha":str}.get(field, Path))
    args = vars(cli.parse_args())
    action = args.pop("action")
    if action == "launch":
        launch(**args, observer_script=Path(__file__))
    elif action == "observe":
        observe(**args)
    else:
        print(json.dumps(replay(**args), indent=2, sort_keys=True))
