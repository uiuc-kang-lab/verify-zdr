"""Run the prearmed notification simulator under the client's public FIFO gate."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile
import time

from check_prearmed_simulator import BINARY
from checkpoint_queue_observer import GatedObserver
from prearmed_trace import CREATE, SET, WIDTH


def trial(binary, bit, seconds):
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        session = root/"session"
        session.mkdir()
        with GatedObserver(session/"readiness.sock", seconds) as observer:
            command = ["strace","-ff","-qq","-o",str(root/"checkpoint.timer"),
                       "-e","trace=timerfd_create,timerfd_settime,read,write","-e","raw=read,write",
                       str(binary),str(observer.deadline),str(observer.path)]
            with subprocess.Popen(command,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE) as child:
                try:
                    while time.monotonic_ns()<observer.deadline+WIDTH+1_000_000_000:
                        traces = list(root.glob("checkpoint.timer.*"))
                        if len(traces)==1:
                            trace = traces[0]
                            observer.client_pid = int(trace.suffix[1:])
                            rows = trace.read_text().splitlines()
                            arms = [m for row in rows if (m:=SET.fullmatch(row))]
                            creates = [m for row in rows if (m:=CREATE.fullmatch(row))]
                            if len(arms)==len(creates)==1 and arms[0][1]==creates[0][1]:
                                fd = int(creates[0][1])
                                if any(re.fullmatch(rf"read\({fd:#x}, 0x[0-9a-f]+, 0x8\)\s+= 0x8",r) for r in rows):
                                    break
                        if child.poll() is not None:
                            raise ValueError("simulator exited before timer")
                        time.sleep(.005)
                    else:
                        raise ValueError("simulator timer read missing")
                    supplied = time.monotonic_ns()
                    stdout, stderr = child.communicate(bytes([bit]), timeout=5)
                    if child.returncode or stdout or stderr:
                        raise ValueError("simulator did not finish its disclosure")
                    event = observer.result(bit)
                    queue = json.loads((session/"checkpoint-queue.json").read_bytes())
                    target = int(arms[0][2])*10**9+int(arms[0][3])
                    if not observer.deadline <= target < observer.deadline+WIDTH or not target<=supplied<=queue["seen_ns"]:
                        raise ValueError("invalid order of target, disclosure and queue gate")
                    socket_fd = queue["blocked_write_fd"]
                    writes = [r for r in trace.read_text().splitlines() if r.startswith("write(")]
                    if len(writes)!=1 or not re.fullmatch(rf"write\({socket_fd:#x}, 0x[0-9a-f]+, 0x1\)\s+= 0x1",writes[0]):
                        raise ValueError("incomplete simulated notification write")
                    return dict(simulator_sha256=BINARY, checkpoint=event, queue=queue,
                                target_ns=target, bit_supplied_ns=supplied)
                finally:
                    if child.poll() is None:
                        child.stdin.close()
                        child.wait(timeout=5)


def compare(real, simulated):
    """Check the common public fixture parameters on independent clock origins."""
    a, b = real["checkpoint"], simulated["checkpoint"]
    left, right = real["prearmed"]["queue_gate"], simulated["queue"]
    from checkpoint_queue_observer import GATE_DELAY
    if (simulated["simulator_sha256"] != BINARY or a["bit"] != b["bit"]
            or a["deadline_ns"]-a["start_ns"] != b["deadline_ns"]-b["start_ns"]
            or left["queued"] != right["queued"] or right["queued"] <= 0
            or left["gate_ns"]-a["deadline_ns"] != GATE_DELAY
            or right["gate_ns"]-b["deadline_ns"] != GATE_DELAY
            or not b["deadline_ns"] <= simulated["target_ns"] < b["deadline_ns"]+WIDTH
            or not simulated["target_ns"] <= simulated["bit_supplied_ns"] <= right["seen_ns"]
            or not right["gate_ns"] <= right["seen_ns"] <= right["first_drain_start_ns"] <= b["observed_ns"]
            or right["blocked_write_fd"] <= 2):
        raise ValueError("different simulated queue gate or disclosure")
    return dict(bit=b["bit"], queued=right["queued"],
                client_receipt_after_gate_ns=a["observed_ns"]-left["gate_ns"],
                simulator_receipt_after_gate_ns=b["observed_ns"]-right["gate_ns"])


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("simulator",type=Path)
    cli.add_argument("bit",type=int,choices=(0,1))
    cli.add_argument("--seconds",type=int,default=30)
    args = cli.parse_args()
    binary = args.simulator.resolve()
    if args.seconds<1 or hashlib.sha256(binary.read_bytes()).hexdigest()!=BINARY:
        raise ValueError("invalid simulation profile")
    print(json.dumps(trial(binary,args.bit,args.seconds),indent=2))
