"""One fixed cleanup opportunity after public EOF on the Linux development host."""
from contextlib import contextmanager
import json
import os
from pathlib import Path
import select
import re
import subprocess
import signal
import threading
import time

OFFSET_NS=100_000_000


def announce_eof(port,report):
    anchor=report.get("public_eof_before_private_join_ns",report.get("public_eof_ns"))
    if port.write(anchor.to_bytes(8,"big"))!=8:
        raise ValueError("incomplete public EOF anchor")
    report["cleanup_anchor_sent_ns"]=time.monotonic_ns()


class RetirementSimulator:
    """Request cleanup from the existing host view; process exit is a separate observation."""
    def __init__(self):
        self.command=None

    def observe(self,event):
        if event["kind"]=="retirement_accepted":
            if self.command is not None:
                raise ValueError("second retirement command in a one-opportunity epoch")
            self.command=dict(kind="retirement_accepted",observed_ns=event["observed_ns"])

    @property
    def events(self):
        return [] if self.command is None else [self.command]


def simulator_acceptances(public_events):
    simulator=RetirementSimulator()
    for event in public_events:
        simulator.observe(event)
    return simulator.events


@contextmanager
def supervise(pid,directory,output):
    fifo=directory/"cleanup-eof"
    os.mkfifo(fifo,0o600)
    # Keep the stable process handle even if a numeric PID is recycled.
    with os.fdopen(os.open(fifo,os.O_RDWR|os.O_NONBLOCK),"rb",buffering=0) as anchor:
        process=os.pidfd_open(pid)
        stop,notify=os.pipe2(os.O_NONBLOCK)
        evidence={}
        errors=[]
        def run():
            try:
                ready=select.select([anchor,stop],[],[])[0]
                if anchor not in ready:
                    return
                body=anchor.read(9)
                if len(body)!=8:
                    raise ValueError("one public EOF timestamp required")
                eof=int.from_bytes(body,"big")
                received=time.monotonic_ns()
                if not 0<eof<=received:
                    raise ValueError("invalid public EOF clock")
                target=eof+OFFSET_NS
                while (remaining:=target-time.monotonic_ns())>0:
                    time.sleep(remaining/1e9)
                # Same measurement and command even if the workload has
                # finished, is running, is stopped, or the sample fails.
                sampled=time.monotonic_ns()
                try:
                    status=Path(f"/proc/{pid}/status").read_text().splitlines()
                    evidence["locked_at_target_bytes"]=int(next(row.split()[1] for row in status
                        if row.startswith("VmLck:")))*1024
                    evidence["state_at_target"]=next(row.split()[1] for row in status if row.startswith("State:"))
                except (OSError,StopIteration,ValueError):
                    evidence["resource_sample_failed"]=True
                evidence["resource_sample_begin_ns"]=sampled
                evidence["pidfd_probe_begin_ns"]=time.monotonic_ns()
                evidence["exited_before_command"]=bool(select.select([process],[],[],0)[0])
                begin=time.monotonic_ns()
                signal.pidfd_send_signal(process,signal.SIGKILL)
                observed=time.monotonic_ns()
                evidence.update(eof_ns=eof,received_ns=received,target_ns=target,
                                command_begin_ns=begin,command_return_seen_ns=observed)
                if not select.select([process],[],[],15)[0]:
                    raise TimeoutError("no worker exit observed after accepted retirement")
                evidence["pidfd_exit_seen_ns"]=time.monotonic_ns()
            except Exception as exc:
                errors.append(exc)
        thread=threading.Thread(target=run)
        trace=None
        monitor=None
        public=[]
        simulator=RetirementSimulator()
        rows=[]
        def observe_returns():
            for line in trace.stderr:
                row=line.strip()
                rows.append(row)
                if re.fullmatch(rf"pidfd_send_signal\({process}, SIGKILL, NULL, 0\)\s+= 0",row):
                    # One observer sees the successful return. Both views use
                    # that event at this point, regardless of actual exit.
                    event=dict(kind="retirement_accepted",observed_ns=time.monotonic_ns())
                    public.append(event)
                    simulator.observe(event)
        try:
            thread.start()
            trace=subprocess.Popen(["sudo","-n","strace","-qq","-e","trace=pidfd_send_signal","-p",str(thread.native_id)],
                                   stderr=subprocess.PIPE,stdout=subprocess.DEVNULL,text=True)
            monitor=threading.Thread(target=observe_returns)
            monitor.start()
            deadline=time.monotonic()+5
            status=Path(f"/proc/self/task/{thread.native_id}/status")
            while not any(row.startswith("TracerPid:") and int(row.split()[1]) for row in status.read_text().splitlines()):
                if trace.poll() is not None or time.monotonic()>=deadline:
                    raise ValueError("public retirement observer did not attach")
                time.sleep(.002)
            yield
        finally:
            # An already queued EOF takes priority over cancellation. Once the
            # clock is armed, session failure cannot bring teardown forward.
            os.write(notify,b"x")
            thread.join()
            if trace is not None:
                trace.wait(timeout=10)
                monitor.join()
                trace.stderr.close()
            os.close(stop)
            os.close(notify)
            os.close(process)
            if evidence and not errors and len(rows)==len(public)==1:
                evidence.update(public_events=public,simulator_events=simulator.events,process_fd=process,return_trace=rows)
                (output/"session/scheduled-retirement.json").write_text(json.dumps(evidence,indent=2)+"\n")
        if errors:
            raise errors[0]
        if not evidence:
            raise ValueError("session ended without a public EOF cleanup opportunity")
        if len(rows)!=1 or len(public)!=1:
            raise ValueError(f"missing or extra retirement command returns: {rows!r}")


def check(session,anchor):
    evidence=json.loads((session/"scheduled-retirement.json").read_bytes())
    events=evidence["public_events"]
    if len(events)!=1 or set(events[0])!={"kind","observed_ns"} or events[0]["kind"]!="retirement_accepted":
        raise ValueError("expected one public retirement acceptance")
    observed=events[0]["observed_ns"]
    clocks=["eof_ns","received_ns","target_ns","command_begin_ns","command_return_seen_ns","pidfd_exit_seen_ns"]
    if "pidfd_probe_begin_ns" in evidence:
        clocks.append("pidfd_probe_begin_ns")
    if any(type(t) is not int or t<=0 for t in [anchor,observed]+[evidence[k] for k in clocks]):
        raise ValueError("expected positive integer monotonic clock readings")
    rows=evidence["return_trace"]
    if len(rows)!=1 or not re.fullmatch(rf"pidfd_send_signal\({evidence['process_fd']}, SIGKILL, NULL, 0\)\s+= 0",rows[0]):
        raise ValueError("unexpected process retirement syscall trace")
    target=anchor+OFFSET_NS
    if (evidence["eof_ns"]!=anchor or evidence["target_ns"]!=target
            or not anchor<=evidence["received_ns"]<=evidence["command_begin_ns"]
            or not target<=evidence["command_begin_ns"]<=observed
            or not evidence["command_begin_ns"]<=evidence["command_return_seen_ns"]<=evidence["pidfd_exit_seen_ns"]
            or evidence["simulator_events"]!=simulator_acceptances(events)):
        raise ValueError("scheduled cleanup or simulator observation differs")
    bounds={}
    if "pidfd_probe_begin_ns" in evidence:
        low=evidence["pidfd_probe_begin_ns"]
        if evidence["exited_before_command"] is not False or not target<=low<=evidence["command_begin_ns"]:
            raise ValueError("reservation had already exited before scheduled retirement")
        bounds["exit_relative_to_public_acceptance_ns"]=[low-observed,evidence["pidfd_exit_seen_ns"]-observed]
    # The pre-call clock is a lower endpoint. Either post-success observer
    # supplies an upper endpoint, regardless of which observer ran first.
    bounds["syscall_acceptance_after_target_ns"]=[
        evidence["command_begin_ns"]-target,min(observed,evidence["command_return_seen_ns"])-target]
    return dict(**bounds,offset_ns=OFFSET_NS,command_entry_lateness_ns=evidence["command_begin_ns"]-target,
                acceptance_after_target_ns=observed-target,
                exit_observation_minus_public_acceptance_ns=evidence["pidfd_exit_seen_ns"]-observed)
