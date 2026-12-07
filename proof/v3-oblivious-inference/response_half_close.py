"""Public fixture that closes the request direction during the response guard."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import json
import socket
import time

from receipt_cut import read_exact


def forward(listener, port, record):
    peer, _ = listener.accept()
    with peer, socket.create_connection(("127.0.0.1", port), timeout=900) as relay:
        peer.settimeout(900)
        for i, width in enumerate((32, None, 48, 48, 1081, 46, 32)):
            source, dest = (peer, relay) if i % 2 == 0 else (relay, peer)
            header = read_exact(source, 4)
            size = int.from_bytes(header, "big")
            if not 0 < size <= 12438 or (width is not None and size != width):
                raise ValueError("unexpected frame at half-close proxy")
            packet = header + read_exact(source, size)
            if i == 6:
                continue  # Client writes the full receipt to its immediate peer.
            before = time.monotonic_ns()
            dest.sendall(packet)
            if i == 4:
                anchor = time.monotonic_ns()
                target = anchor + 180_500_000_000
                while (left := target - time.monotonic_ns()) > 0:
                    time.sleep(left / 1_000_000_000)
                start = time.monotonic_ns()
                relay.shutdown(socket.SHUT_WR)
                timing = dict(request_send_return_ns=anchor, target_ns=target, shutdown_start_ns=start,
                              shutdown_return_ns=time.monotonic_ns())
                record.write_text(json.dumps(timing, indent=2) + "\n")
            elif i == 5:
                timing["response_forward_start_ns"] = before
                record.write_text(json.dumps(timing, indent=2) + "\n")
        if relay.recv(1) or peer.recv(1):
            raise ValueError("trailing bytes at half-close proxy")


@contextmanager
def proxy(port, record):
    with socket.socket() as listener, ThreadPoolExecutor(max_workers=1) as pool:
        listener.bind(("127.0.0.1", 0))
        listener.listen(1)
        listener.settimeout(30)
        task = pool.submit(forward, listener, port, record)
        yield listener.getsockname()[1]
        task.result(timeout=920)
