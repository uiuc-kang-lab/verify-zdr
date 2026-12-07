"""Exercise two native TCP sockets with a proved return decoder and a pending peek."""
import errno
import json
from pathlib import Path
import re
import socket
import subprocess
import sys
import threading
import time


def exercise(header):
    with socket.socket() as server:
        server.bind(("127.0.0.1", 0))
        server.listen()
        with (socket.create_connection(server.getsockname()) as slow_writer, server.accept()[0] as slow,
              socket.create_connection(server.getsockname()) as fast_writer, server.accept()[0] as fast):
            result = []

            def wait_for_byte():
                result.append(slow.recv(1, socket.MSG_PEEK))

            thread = threading.Thread(target=wait_for_byte)
            thread.start()
            try:
                # The tracer checks the actual recvfrom number, arguments and
                # thread ordering separately. Wait until the task is inside it.
                proc = Path(f"/proc/self/task/{thread.native_id}/syscall")
                deadline = time.monotonic() + 5
                while True:
                    fields = proc.read_text().split()
                    if (len(fields) >= 5 and fields[0] != "-1" and int(fields[1], 0) == slow.fileno()
                            and int(fields[3], 0) == 1 and int(fields[4], 0) == socket.MSG_PEEK):
                        break
                    if time.monotonic() >= deadline:
                        raise RuntimeError("worker did not enter one-byte peek")
                    time.sleep(0.001)
                fast.setblocking(False)
                try:
                    fast.recv(1, socket.MSG_PEEK)
                except BlockingIOError as exc:
                    if exc.errno != errno.EAGAIN:
                        raise
                else:
                    raise ValueError("expected EAGAIN")
                fast_writer.shutdown(socket.SHUT_WR)
                fast.setblocking(True)
                if fast.recv(1, socket.MSG_PEEK) != b"":
                    raise ValueError("expected EOF")
                slow_writer.sendall(header)
            finally:
                slow_writer.shutdown(socket.SHUT_WR)
                thread.join(5)
            if result != [header[:1]]:
                raise ValueError("different delayed result")
            return dict(slow=[thread.native_id, slow.fileno()], fast=[threading.get_native_id(), fast.fileno()])


def replay(work, program, classifier):
    trace = work / "pending"
    run = subprocess.run(["strace", "-f", "-qq", "-e", "trace=recvfrom", "-e", "raw=recvfrom", "-o", trace,
                          sys.executable, "-B", program, "--pending-child"], capture_output=True, text=True, timeout=15)
    if run.returncode:
        raise ValueError(run.stderr)
    sockets = json.loads(run.stdout)
    slow, fast = sockets["slow"], sockets["fast"]
    if slow[0] == fast[0] or slow[1] == fast[1]:
        raise ValueError("reused thread or descriptor")
    # Entries carry a descriptor. A resumed exit carries only a task and
    # return class. A single strace line for a completed call contains both.
    entry = re.compile(r"(\d+)\s+recvfrom\((0x[0-9a-f]+), 0x[0-9a-f]+, 0x1, 0x2, 0, 0")
    resume = re.compile(r"(\d+)\s+<\.\.\. recvfrom resumed>")
    result = re.compile(r"\)\s+= (0x1|0|-1 EAGAIN)(?: \(.*\))?")
    routes = {slow[1]: "slow", fast[1]: "fast"}
    inflight = {}
    cuts = []
    for line in trace.read_text().splitlines():
        line = line.strip()
        match = entry.match(line)
        if match:
            task, fd = int(match[1]), int(match[2], 16)
            if task in inflight or fd not in routes:
                raise ValueError(line)
            inflight[task] = routes[fd]
            cuts.append(["enter", routes[fd], sorted(inflight.values())])
            tail = line[match.end():].strip()
            if tail == "<unfinished ...>":
                continue
        else:
            match = resume.match(line)
            if not match:
                raise ValueError(line)
            task = int(match[1])
            tail = line[match.end():]
        returned = result.fullmatch(tail)
        if task not in inflight or not returned:
            raise ValueError(line)
        raw = -errno.EAGAIN if returned[1] == "-1 EAGAIN" else int(returned[1], 0)
        value = subprocess.check_output([classifier, str(raw)], text=True).strip()
        cuts.append(["exit", inflight.pop(task), value, sorted(inflight.values())])
    if cuts != [
        ["enter", "slow", ["slow"]],
        ["enter", "fast", ["fast", "slow"]], ["exit", "fast", "EAGAIN", ["slow"]],
        ["enter", "fast", ["fast", "slow"]], ["exit", "fast", "EOF", ["slow"]],
        ["exit", "slow", "00", []],
    ]:
        raise ValueError(str(cuts))
    return cuts
