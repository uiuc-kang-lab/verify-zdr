"""Observe both signal return paths of a blocked native Linux TCP peek."""
import ctypes
import errno
import json
import os
from pathlib import Path
import re
import select
import signal
import socket
import subprocess
import sys
import threading
import time


def exercise(header, restart):
    libc = ctypes.CDLL(None, use_errno=True)
    recv = libc.recv
    recv.argtypes = (ctypes.c_int, ctypes.c_void_p, ctypes.c_size_t, ctypes.c_int)
    recv.restype = ctypes.c_ssize_t
    task = threading.get_native_id()
    recipient = threading.get_ident()
    signal.signal(signal.SIGUSR1, lambda *_: None)
    signal.siginterrupt(signal.SIGUSR1, not restart)
    with socket.socket() as server:
        server.bind(("127.0.0.1", 0))
        server.listen()
        with (socket.create_connection(server.getsockname()) as writer, server.accept()[0] as reader,
              socket.create_connection(server.getsockname()) as peer, server.accept()[0] as sibling):
            notify, wake = os.pipe2(os.O_NONBLOCK | os.O_CLOEXEC)
            signal.set_wakeup_fd(wake)
            peer.shutdown(socket.SHUT_WR)
            sent = threading.Event()

            def interrupt():
                try:
                    syscall = Path(f"/proc/self/task/{task}/syscall")
                    deadline = time.monotonic() + 5
                    while time.monotonic() < deadline:
                        fields = syscall.read_text().split()
                        if (len(fields) >= 5 and fields[0] != "-1" and int(fields[1], 0) == reader.fileno()
                                and int(fields[3], 0) == 1 and int(fields[4], 0) == socket.MSG_PEEK):
                            break
                        time.sleep(0.001)
                    else:
                        return
                    signal.pthread_kill(recipient, signal.SIGUSR1)
                    if not select.select([notify], [], [], 5)[0] or os.read(notify, 1) != bytes([signal.SIGUSR1]):
                        return
                    writer.sendall(header)
                    sent.set()
                finally:
                    writer.shutdown(socket.SHUT_WR)

            thread = threading.Thread(target=interrupt)
            thread.start()
            try:
                buf = ctypes.create_string_buffer(b"X", 1)
                count = recv(reader.fileno(), buf, 1, socket.MSG_PEEK)
                err = ctypes.get_errno()
                if restart:
                    if count != 1 or buf.raw != header[:1]:
                        raise ValueError("missing restarted byte")
                else:
                    if count != -1 or err != errno.EINTR or buf.raw != b"X":
                        raise ValueError("missing interrupted return")
                    if recv(sibling.fileno(), buf, 1, socket.MSG_PEEK) != 0:
                        raise ValueError("expected sibling EOF")
                thread.join(6)
                if not sent.is_set():
                    raise ValueError("signal delivery was not witnessed")
                return [task, reader.fileno(), sibling.fileno()]
            finally:
                thread.join(6)
                signal.set_wakeup_fd(-1)
                os.close(wake)
                os.close(notify)


def replay(work, program, classifier):
    if os.uname().machine != "x86_64":
        raise ValueError("the restart fixture pins the x86_64 recvfrom syscall number")
    results = {}
    for mode in ("interrupt", "restart"):
        trace = work / mode
        run = subprocess.run(["strace", "-qq", "-e", "trace=recvfrom,rt_sigreturn", "-e", "raw=recvfrom",
                              "-o", trace, sys.executable, "-B", program, "--signal-child", mode],
                             capture_output=True, text=True, timeout=15)
        if run.returncode:
            raise ValueError(run.stderr)
        task, reader, sibling = json.loads(run.stdout)
        routes = {reader: "original", sibling: "sibling"}
        if len(routes) != 2:
            raise ValueError("sockets share a descriptor")
        cuts, suspended = [], []
        for line in trace.read_text().splitlines():
            call = re.fullmatch(r"recvfrom\((0x[0-9a-f]+), 0x[0-9a-f]+, 0x1, 0x2, 0, 0\)\s+= (.*)", line)
            if call:
                route = routes[int(call[1], 16)]
                cuts.append(["enter", route])
                if re.fullmatch(r"-1 ERESTARTSYS \(.*\)", call[2]):
                    suspended.append(route)
                    cuts.append(["suspend", route])
                elif call[2] in ("0", "0x1"):
                    raw = str(int(call[2], 0))
                    result = subprocess.check_output([classifier, raw], text=True).strip()
                    cuts.append(["exit", route, result])
                else:
                    raise ValueError(line)
            elif re.fullmatch(r"--- SIGUSR1 \{si_signo=SIGUSR1, si_code=SI_TKILL, si_pid="
                              + str(task) + r", si_uid=\d+\} ---", line):
                cuts.append(["signal", "SIGUSR1"])
            elif restore := re.fullmatch(r"rt_sigreturn\(\{mask=\[\]\}\)\s+= (45|-1 EINTR \(.*\))", line):
                raw = "45" if restore[1] == "45" else str(-errno.EINTR)
                decision = subprocess.check_output([classifier, raw, "restore"], text=True).strip()
                cuts.append(["restore", suspended.pop(), decision])
            else:
                raise ValueError(line)
        restart = mode == "restart"
        final_route = "original" if restart else "sibling"
        expected = [["enter", "original"], ["suspend", "original"], ["signal", "SIGUSR1"],
                    ["restore", "original", "restart" if restart else "EINTR"], ["enter", final_route],
                    ["exit", final_route, "00" if restart else "EOF"]]
        if cuts != expected or suspended:
            raise ValueError(str(cuts))
        results[mode] = cuts
    return results
