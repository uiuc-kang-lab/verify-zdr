"""Check offer receive demands against actual stopped loopback executions."""
import argparse
import os
from pathlib import Path
import re
import shutil
import socket
import subprocess
import tempfile

from addressed_reference import digest
from replay_session import read_frames
from trusted_mailbox_epoch import EARLY_CUTOFF_CLIENT, PRELOADED_CLIENT


def run(client, policy, role, payload, interrupt):
    with tempfile.TemporaryDirectory() as temp, socket.socket() as listener:
        listener.bind(("127.0.0.1", 0))
        listener.listen()
        listener.settimeout(5)
        trace = Path(temp) / "reads"
        command = ["strace", "-s", "0", "-o", str(trace), "-e", "trace=recvfrom"]
        if interrupt:
            command.extend(["-e", f"inject=recvfrom:error=EINTR:when={interrupt}"])
        command.extend([client, policy, f"127.0.0.1:{listener.getsockname()[1]}", "2"])
        child = subprocess.Popen(command, env=dict(os.environ, V3_TRUSTED_CLIENT_ROLE=role),
                                 stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        try:
            with listener.accept()[0] as peer:
                peer.settimeout(5)
                peer.sendall(payload)
                peer.shutdown(socket.SHUT_WR)
                challenge = bytearray()
                while chunk := peer.recv(64):
                    challenge.extend(chunk)
                assert len(challenge)==36 and challenge[:4]==(32).to_bytes(4,"big")
            stdout, stderr = child.communicate(timeout=5)
            assert child.returncode==1 and not stdout and b"request failed" in stderr
        finally:
            child.kill()
            child.wait()

        calls = []
        for line in trace.read_text().splitlines():
            if line.startswith("recvfrom("):
                match = re.fullmatch(r'recvfrom\(\d+, .+?, (\d+), 0, NULL, NULL\)\s+= (.*)', line)
                assert match, line
                calls.append((int(match[1]), match[2]))
        return calls


def check_trace(payload, calls, interrupt):
    used = 0
    end = 4
    closed = False
    for number, (demand, result) in enumerate(calls, 1):
        assert not closed and demand == end-used
        if number == interrupt:
            assert "EINTR" in result and "(INJECTED)" in result
            continue
        count = int(result)
        assert 0 <= count <= min(demand, len(payload)-used)
        used += count
        if count == 0:
            assert used == len(payload)
            closed = True
        elif used == end:
            if end == 4:
                n = int.from_bytes(payload[:4], "big")
                closed = not 0 < n <= 16560
                end += n
            else:
                closed = True
    assert closed and (not interrupt or interrupt <= len(calls))


def rejected_offers():
    folder = Path(__file__).resolve().parent / "sampled-clock-accepted-genuine-fixture"
    offer = read_frames((folder / "public-frames.bin").read_bytes())["offer"]
    # Fixed-width changes to magic, request limit, configuration digest, and COSE.
    for start, replacement in ((0, b"X"), (164, bytes(4)), (132, bytes([offer[132] ^ 1])), (176, b"\xff")):
        changed = offer[:start] + replacement + offer[start+len(replacement):]
        assert len(changed) == len(offer) and changed != offer
        yield len(changed).to_bytes(4, "big") + changed


def check_clock_calls(client, policy):
    from capture_verification_second import record_clock_returns
    # A separate inode isolates these observations from other invocations.
    with tempfile.TemporaryDirectory() as tmp:
        image = Path(tmp) / "nitro-client"
        shutil.copy2(client, image)
        for role in ("genuine", "cover"):
            for index, payload in enumerate(rejected_offers()):
                output = Path(tmp) / f"{role}-{index}.trace"
                with record_clock_returns(image, output):
                    calls = run(image, policy, role, payload, 0)
                check_trace(payload, calls, 0)
                assert sum(int(count) for _, count in calls) == len(payload)
                lines = output.read_text().splitlines()
                count, = (line for line in lines if line.startswith("# entries-in-buffer/entries-written:"))
                events = [line for line in lines if line.strip() and not line.startswith("#")]
                expected = int(index == 3)  # Only the changed evidence passes the three public gates.
                assert count.split()[2] == f"{expected}/{expected}" and len(events) == expected
                assert all(re.search(r"nitro-client-\d+ .*clock_return: .* tag=1 second=\d+$", e) for e in events)
    print("Native clock returns matched all three public rejection gates and the evidence control for both roles.")


def check(client, policy):
    if digest(client) not in (PRELOADED_CLIENT, EARLY_CUTOFF_CLIENT):
        raise ValueError("expected a pinned fixed-input or early-cutoff client")
    cases = [(b"\0\0", 0), (b"", 1)]
    for declared, body, interrupt in [(0,b"",0),(16561,b"",0),(2**32-1,b"",0),
                                      (16560,b"partial",0),(17,b"abc",2),(1,b"x",0)]:
        cases.append((declared.to_bytes(4,"big")+body, interrupt))
    for role in ("genuine","cover"):
        for payload, interrupt in cases:
            check_trace(payload, run(client,policy,role,payload,interrupt), interrupt)
        for payload in rejected_offers():
            calls = run(client, policy, role, payload, 0)
            check_trace(payload, calls, 0)
            assert sum(int(count) for _, count in calls) == len(payload)
    print("Verified eight framing outcomes and four complete rejected offers for each role.")


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client", type=Path)
    cli.add_argument("policy", type=Path)
    cli.add_argument("--clock-calls", action="store_true", help="also record the native verifier clock returns")
    args = cli.parse_args()
    check(args.client, args.policy)
    if args.clock_calls:
        check_clock_calls(args.client, args.policy)
