"""Exercise the actual fixed cleanup opportunity on completed and unfinished work."""
from copy import deepcopy
import argparse
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

from scheduled_retirement import announce_eof,check,simulator_acceptances,supervise


def exercise(unfinished,abort_after_eof=False):
    # This test owns the child and its process handle for the entire epoch.
    code='import os,time; os.write(1,b"R"); '
    code+='exec("while True: pass")' if unfinished else 'time.sleep(60)'
    with TemporaryDirectory() as tmp,subprocess.Popen([sys.executable,"-c",code],stdout=subprocess.PIPE) as child:
        root=Path(tmp)
        (root/"session").mkdir()
        try:
            assert child.stdout.read(1)==b"R"
            try:
                with supervise(child.pid,root,root):
                    with os.fdopen(os.open(root/"cleanup-eof",os.O_WRONLY|os.O_NONBLOCK),"wb",buffering=0) as port:
                        eof=time.monotonic_ns()
                        announce_eof(port,dict(public_eof_ns=eof))
                    if abort_after_eof:
                        raise InterruptedError("collector stopped after its public EOF")
            except InterruptedError:
                if not abort_after_eof:
                    raise
            assert child.wait(timeout=2)==-9
            check(root/"session",eof)
            path=root/"session/scheduled-retirement.json"
            original=json.loads(path.read_bytes())
            for field in ("target_ns","command_begin_ns","simulator_events","return_trace","exited_before_command","pidfd_probe_begin_ns"):
                changed=deepcopy(original)
                if field=="target_ns":
                    changed[field]+=1
                elif field=="command_begin_ns":
                    changed[field]=changed["target_ns"]-1
                elif field=="simulator_events":
                    changed[field][0]["observed_ns"]-=1
                elif field=="exited_before_command":
                    changed[field]=True
                elif field=="pidfd_probe_begin_ns":
                    changed[field]=float(changed[field])
                else:
                    changed[field].append(changed[field][0])
                path.write_text(json.dumps(changed))
                try:
                    check(root/"session",eof)
                except ValueError:
                    pass
                else:
                    raise AssertionError(f"accepted invalid {field}")
        finally:
            if child.poll() is None:
                child.kill()


def stop_fixture(run,worker,decoder):
    from standby_worker import PREARMED_BUILDS,digest,locked_bytes
    proc=Path(f"/proc/{worker}")
    peer=Path(f"/proc/{decoder}")
    handle=os.pidfd_open(worker)
    try:
        if (not (peer/"root/result").samefile(run) or not (peer/"root/standby-port/grant").samefile(proc/"root/grant")
                or not (peer/"root/standby-port/cleanup-eof").exists()
                or (peer/"cmdline").read_bytes()!=b"/reference\0open\0" or digest(proc/"exe") not in PREARMED_BUILDS):
            raise ValueError("worker and started decoder must belong to this scheduled fixture")
        begin=time.monotonic_ns()
        signal.pidfd_send_signal(handle,signal.SIGSTOP)
        deadline=time.monotonic()+5
        while not any(row.startswith("State:") and row.split()[1]=="T" for row in (proc/"status").read_text().splitlines()):
            if time.monotonic()>=deadline:
                raise ValueError("worker did not enter stopped state")
            time.sleep(.001)
        evidence=dict(command="SIGSTOP",begin_ns=begin,seen_ns=time.monotonic_ns(),
                      state="T",locked_bytes=locked_bytes(worker))
        (run/"session/held-worker.json").write_text(json.dumps(evidence,indent=2)+"\n")
    finally:
        os.close(handle)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hold",nargs=3,metavar=("RUN","WORKER_PID","DECODER_PID"))
    args=parser.parse_args()
    if args.hold:
        stop_fixture(Path(args.hold[0]),int(args.hold[1]),int(args.hold[2]))
    else:
        assert not simulator_acceptances([dict(kind="issue",observed_ns=1),dict(kind="exit",observed_ns=2)])
        acceptance=dict(kind="retirement_accepted",observed_ns=3)
        assert simulator_acceptances([dict(acceptance,private_progress=123)])==[acceptance]
        exercise(False)
        exercise(True,abort_after_eof=True)
        print("parked and actively computing children retired; early, repeated and asymmetric observations rejected")
